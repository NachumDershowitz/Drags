(* A general obstruction to weak pushouts of finite drags.
   An arm vertex is exposed in a cocone if its image is not that of
   an internal vertex of either arm.  We build finite test cocones
   by stratifying a single such cocone; no unfolding hypothesis on
   the test cocones is needed. *)
From Coq Require Import List Bool Arith Lia Arith.Cantor.
Require Import Sharing Category.
Import ListNotations.
Set Implicit Arguments.

Definition at_level i x := Cantor.to_nat (x,i).
Definition base v := fst (Cantor.of_nat v).
Definition level v := snd (Cantor.of_nat v).
Lemma at_base i x : base (at_level i x) = x.
Proof. unfold base,at_level; rewrite cancel_of_to; auto. Qed.
Lemma at_depth i x : level (at_level i x) = i.
Proof. unfold level,at_level; rewrite cancel_of_to; auto. Qed.

Section Layers.
Variable H:graph.
Variable z n:nat.
Definition advance v :=
 if (level v =? 0) && negb (base v =? z) then 0
 else Nat.min (S (level v)) n.
Definition lifted :=
 Graph (nodup Nat.eq_dec
         (flat_map (fun i=>map (at_level i) (verts H)) (seq 0 (S n))))
       (fun v=>label H (base v))
       (fun v=>map (at_level (advance v)) (args H (base v)))
       (fun _=>1).
Lemma lift_live i x : i<=n -> live H x -> live lifted (at_level i x).
Proof.
 intros I X. unfold live, lifted, verts. cbn [Wiring.names].
 apply nodup_In. apply in_flat_map. exists i. split.
 - apply in_seq; lia.
 - apply in_map;exact X.
Qed.
Lemma project_live v : live lifted v -> live H (base v).
Proof.
 unfold live,lifted,verts. cbn [Wiring.names].
 rewrite nodup_In,in_flat_map. intros [i [_ M]].
 apply in_map_iff in M. destruct M as [x [<- X]]. rewrite at_base. exact X.
Qed.
Lemma advance_le v : advance v<=n.
Proof. unfold advance. destruct (_ && _)%bool;lia. Qed.
Lemma lifted_obj ar : object ar H -> object ar lifted.
Proof.
 intros [O [R _]]. split.
 - constructor.
   + apply NoDup_nodup.
   + intros x y X Y. apply in_map_iff in Y. destruct Y as [u [<- U]].
     apply lift_live; [apply advance_le|]. eapply closed_args; eauto using project_live.
   + intros x a X L. change (map (at_level (advance x)) (args H (base x))=[]).
     rewrite (leaf O _ (project_live _ X) L); reflexivity.
 - split.
   + intros x a X L. change (length (map (at_level (advance x)) (args H (base x)))=ar a).
     rewrite length_map. exact (R _ _ (project_live _ X) L).
   + intros x X; right. exists (Iroot x 0). split; [split;auto|auto].
Qed.

(* Equalities of incidences must also be preserved.  Edges leaving z
   cannot be images of arm edges.  When arm roots had been mapped to
   such edges, redirect them to the new roots at their old heads. *)
Definition liftpin j :=
 match j with
 | Iedge u i => if u =? z then Iroot (at_level 0 (head H j)) 0
                else Iedge (at_level 0 u) i
 | Iroot u _ => Iroot (at_level 0 u) 0
 end.
Definition embed : cmap := (at_level 0,liftpin).
Lemma lift_args x : x<>z ->
 args lifted (at_level 0 x) = map (at_level 0) (args H x).
Proof.
 intro N. change (map (at_level (advance (at_level 0 x))) (args H (base (at_level 0 x)))=map (at_level 0) (args H x)).
 unfold advance. rewrite at_base,at_depth,(proj2 (Nat.eqb_neq _ _) N). reflexivity.
Qed.
Lemma lift_valid (O:graph_ok H) j : valid H j ->
 valid lifted (liftpin j) /\ head lifted (liftpin j)=at_level 0 (head H j).
Proof.
 intro V. assert (T:live lifted (at_level 0 (head H j))) by
   (apply lift_live; [lia|exact (head_in O j V)]).
 destruct j as [u i|u i]; cbn [liftpin].
 - destruct (u =? z) eqn:E; [split;[split;auto|auto]|].
   apply Nat.eqb_neq in E. cbn [valid head]. rewrite lift_args by auto.
   destruct V as [U I]. rewrite length_map. split.
   + split; [apply lift_live; auto;lia|auto].
   + exact (map_nth (at_level 0) (args H u) 0 i).
 - split;[split;auto|auto].
Qed.
Lemma lift_bisim x y : bisim H H x y ->
 bisim lifted lifted (at_level 0 x) (at_level 0 y).
Proof.
 intro B. exists (fun u v=>live lifted u /\ live lifted v /\ bisim H H (base u) (base v)).
 split.
 - intros u v [U [V F]]. destruct (bisim_step F) as [J [K [L W]]].
   split;[auto|]. split;[auto|]. split;[exact L|].
   eapply all_map;[|exact W].
   intros r s M. destruct (bisim_step M) as [P [Q _]]. rewrite !at_base.
   repeat split;auto;apply lift_live;auto using advance_le.
 - destruct (bisim_step B) as [U [V _]]. rewrite !at_base.
   repeat split;auto;apply lift_live;auto;lia.
Qed.
Lemma lift_arm (O:graph_ok H) A (D:graph_ok A) f (F:arrow A H f)
   (N:forall x, internal A x -> cv f x<>z) : arrow A lifted (comp embed f).
Proof.
 constructor.
 - intros x X;apply lift_live;[lia|exact (v_live F x X)].
 - intros x X. destruct (v_internal F X) as [L W].
   change (label H (base (at_level 0 (cv f x)))=label A x /\
     args lifted (at_level 0 (cv f x))=map (fun a=>at_level 0 (cv f a)) (args A x)).
   rewrite at_base,lift_args,W,map_map by auto. auto.
 - intros u i V. change (liftpin (ci f (Iedge u i))=Iedge (at_level 0 (cv f u)) i).
   rewrite (i_edge F V). cbn [liftpin]. rewrite (proj2 (Nat.eqb_neq _ _) (N u (edge_int D V))). auto.
 - intros j V. exact (proj1 (lift_valid O _ (i_valid F _ V))).
 - intros j V. pose proof (proj2 (lift_valid O _ (i_valid F _ V))) as E.
   rewrite (i_commute F j V) in E;exact E.
 - intros x y a X Y L M. apply lift_bisim. eapply v_sprout; eauto.
Qed.

(* For every initial segment of a path of length n mapped into the
   test graph, its terminal vertex is mapped to the matching level. *)
Inductive walk (G:graph) (u:nat) : nat -> nat -> Prop :=
 | stay : live G u -> walk G u 0 u
 | along : forall i x y, walk G u i x -> In y (args G x) -> walk G u (S i) y.
Lemma walk_live G u i x : graph_ok G -> walk G u i x -> live G x.
Proof. intros O W; induction W;eauto using closed_args. Qed.
Lemma walk_zero G u i x : walk G u i x -> i=0 -> x=u.
Proof. intros W E;inversion W;congruence. Qed.
Lemma level_walk G u i x h (O:graph_ok G) (F:arrow G lifted h)
 (T:cv h u=at_level 0 z) (W:walk G u i x) :
 i<=n -> level (cv h x)=i.
Proof.
 induction W as [X|i x y W IH E];intro I.
 - rewrite T,at_depth;auto.
 - specialize (IH ltac:(lia)).
   assert (J:internal G x).
   { split;[eapply walk_live;eauto|]. destruct (label G x) eqn:L;eauto.
     rewrite (leaf O _ (walk_live O W) L) in E. contradiction. }
   assert (A:In (cv h y) (args lifted (cv h x))).
   { rewrite (proj2 (v_internal F J)). now apply in_map. }
   apply in_map_iff in A. destruct A as [v [<- V]]. rewrite at_depth.
   unfold advance. rewrite IH. destruct i.
   + rewrite (walk_zero W eq_refl),T,at_base,!Nat.eqb_refl. cbn [andb negb]. lia.
   + cbn [Nat.eqb andb]. lia.
Qed.
End Layers.

Lemma prefix G u n y (W:walk G u n y) i (I:i<=n) :
 exists x, walk G u i x.
Proof.
 induction W as [X|j x y W IH E].
 - assert (i=0) by lia. subst. exists u; constructor;auto.
 - destruct (Nat.eq_dec i (S j)) as [->|N]; [exists y;econstructor;eauto|apply IH;lia].
Qed.
Lemma layered_bound H z n G u y h (O:graph_ok G) (F:arrow G (lifted H z n) h)
 (T:cv h u=at_level 0 z) (W:walk G u n y) : S n <= length (verts G).
Proof.
 assert (C:incl (seq 0 (S n)) (map (fun x=>level (cv h x)) (verts G))).
 { intros i I. apply in_seq in I. destruct (prefix W (i:=i) ltac:(lia)) as [x X].
   apply in_map_iff; exists x; split.
   - exact (level_walk O F T X ltac:(lia)).
   - exact (walk_live O X). }
 pose proof (NoDup_incl_length (seq_NoDup _ _) C) as B.
 rewrite length_seq,length_map in B; exact B.
Qed.

Section Obstruction.
Variable ar : nat -> nat.
Variables K A B : graph.
Variables a b : cmap.
Definition cocone P p q :=
 object ar P /\ arrow A P p /\ arrow B P q /\ same K (comp p a) (comp q b).
Definition weak_pushout P p q :=
 cocone P p q /\ forall H r s, cocone H r s ->
   exists h, arrow P H h /\ same A (comp h p) r /\ same B (comp h q) s.
Variable x:nat.
Definition exposed H r s :=
 cocone H r s /\
 (forall u, internal A u -> cv r u <> cv r x) /\
 (forall v, internal B v -> cv s v <> cv r x).
Hypotheses (OA:graph_ok A) (OB:graph_ok B) (X:live A x).
Lemma test_cocone H r s (E:exposed H r s) n :
 cocone (lifted H (cv r x) n)
        (comp (embed H (cv r x)) r) (comp (embed H (cv r x)) s).
Proof.
 destruct E as [[O [R [S [V J]]]] [U W]].
 split;[exact (lifted_obj _ _ O)|].
 split;[exact (lift_arm _ (proj1 O) OA R U)|].
 split;[exact (lift_arm _ (proj1 O) OB S W)|].
 split.
 - intros t T; exact (f_equal (at_level 0) (V t T)).
 - intros j D; exact (f_equal (liftpin H (cv r x)) (J j D)).
Qed.

(* No weak pushout can contain even one path of length |V_P|
   from the image of an arm vertex exposed in some cocone. *)
Theorem weak_pushout_bound H r s (E:exposed H r s) P p q
 (U:weak_pushout P p q) y :
 ~ walk P (cv p x) (length (verts P)) y.
Proof.
 intro W. destruct U as [[O _] F].
 destruct (F _ _ _ (test_cocone E (length (verts P)))) as [h [M [[V _] _]]].
 assert (T:cv h (cv p x)=at_level 0 (cv r x)) by exact (V x X).
 pose proof (layered_bound (proj1 O) M T W). lia.
Qed.

Theorem no_weak_pushout H r s (E:exposed H r s)
 (forced:forall P p q, cocone P p q -> forall n, exists y, walk P (cv p x) n y) :
 ~ exists P p q, weak_pushout P p q.
Proof.
 intros [P [p [q U]]]. destruct (forced _ _ _ (proj1 U) (length (verts P))) as [y W].
 exact (weak_pushout_bound E U W).
Qed.
End Obstruction.
