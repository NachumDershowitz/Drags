From Coq Require Import List Bool Arith Lia.
Require Import Sharing Category Matching Reconstruction PushoutPaths.
Import ListNotations.
Set Implicit Arguments.

(* Uniform construction for every finite family of drags and arbitrary
   diagram equations between them. A family of arrows need not contain
   identities or composites to generate the cocone constraints. *)

Definition missing := Iroot 0 0.
Fixpoint locate (j:pin) (l:list pin) :=
 match l with
 | [] => 0
 | h::t => if pin_eq h j then 0 else S (locate j t)
 end.
Lemma locate_back j l :
 In j l -> locate j l < length l /\ nth (locate j l) l missing = j.
Proof.
 induction l as [|h t IH];[contradiction|]. simpl.
 intros M. destruct (pin_eq h j) as [E|N].
 - split;auto;lia.
 - destruct (IH ltac:(tauto));split;auto;lia.
Qed.
Lemma locate_index i l (N:NoDup l) (L:i<length l) :
 locate (nth i l missing) l=i.
Proof.
 pose proof (locate_back _ _ (@nth_In pin i l missing L)) as [B E].
 apply ((proj1 (NoDup_nth l missing)) N);auto.
Qed.
Lemma obj_good ar D (O:object ar D) : Wiring.Good ar D.
Proof.
 destruct O as [U [R Q]]. constructor.
 - exact (once U).
 - intros x V. change (length (args D x)=Wiring.degree ar (label D x)).
   destruct (label D x) eqn:E.
   + eapply R;eauto.
   + rewrite (leaf U _ V E); reflexivity.
 - exact (closed_args U).
Qed.

Section Diagrams.
Variable ar:nat->nat.
Variable J:list nat.
Variable A:nat->graph.
Variable D:nat->nat->cmap->Prop.
Definition family := nat -> cmap.
Definition arms (P:graph) (f:family) := forall i, In i J -> arrow (A i) P (f i).
Definition cone P (f:family) :=
 object ar P /\ arms P f /\
 (forall i j a,In i J->In j J->D i j a->arrow (A i) (A j) a->
       same (A i) (comp (f j) a) (f i)).
Definition med P (f:family) H (g:family) m :=
 arrow P H m /\ forall i, In i J -> same (A i) (comp m (f i)) (g i).
Definition weak P f :=
 cone P f /\ forall H g, cone H g -> exists m, med P f H g m.
Definition colim P f :=
 weak P f /\ forall H g m n, cone H g ->
    med P f H g m -> med P f H g n -> same P m n.
Definition seeds (f:family) := flat_map (fun i=>map (cv (f i)) (verts (A i))) J.
Definition hits (f:family) := flat_map (fun i=>map (ci (f i)) (pins (A i))) J.
Lemma is_seed f x :
 In x (seeds f) <-> exists i y, In i J /\ live (A i) y /\ cv (f i) y=x.
Proof.
 unfold seeds. rewrite in_flat_map;split.
 - intros [i [I V]]. apply in_map_iff in V as [y [Y L]]. eauto 8.
 - intros [i [y [I [L <-]]]]. exists i;split;[auto|apply in_map;auto].
Qed.
Lemma is_hit f x :
 In x (hits f) <-> exists i j, In i J /\ valid (A i) j /\ ci (f i) j=x.
Proof.
 unfold hits. rewrite in_flat_map;split.
 - intros [i [I V]]. apply in_map_iff in V as [y [Y L]].
   apply pins_spec in L. eauto 8.
 - intros [i [y [I [L <-]]]]. exists i;split;[auto|apply in_map;apply pins_spec;auto].
Qed.
Definition generated P f :=
  (forall x, live P x -> reached P (seeds f) x) /\
  (forall v j, valid P (Iroot v j) -> In (Iroot v j) (hits f)).
Lemma seed_live P f (F:arms P f) : incl (seeds f) (verts P).
Proof.
 intros x V. apply is_seed in V as [i [y [I [Y <-]]]]. exact (v_live (F i I) y Y).
Qed.
Lemma hit_valid P f (F:arms P f) j : In j (hits f) -> valid P j.
Proof.
 intro V. apply is_hit in V as [i [y [I [Y <-]]]]. exact (i_valid (F i I) y Y).
Qed.
Lemma all_live P f x (O:graph_ok P) (F:arms P f) :
 reached P (seeds f) x -> live P x.
Proof.
 intros W. induction W.
 - apply (seed_live F);auto.
 - eapply closed_args;eauto.
Qed.
Lemma child_vertex G u x (O:graph_ok G) (U:live G u) (L:In x (args G u)) :
 internal G u.
Proof.
 split;auto. destruct (label G u) eqn:E;eauto.
 rewrite (leaf O _ U E) in L;contradiction.
Qed.
Lemma on_children P H m n (O:graph_ok P)
 (M:arrow P H m) (N:arrow P H n) u x (U:live P u) (V:In x (args P u))
 (E:cv m u=cv n u) : cv m x=cv n x.
Proof.
 pose proof (@child_vertex P u x O U V) as X.
 assert (W: map (cv m) (args P u)=map (cv n) (args P u))
   by (rewrite <- (proj2 (v_internal M X)), <- (proj2 (v_internal N X)), E;auto).
 revert V W. induction (args P u) as [|y l IH];simpl;[contradiction|].
 intros [<-|V] W;inversion W;auto.
Qed.
Theorem generated_joint_epi P f (O:graph_ok P) (F:arms P f) (G:generated P f)
 H m n (M:arrow P H m) (N:arrow P H n)
 (W:forall i, In i J -> same (A i) (comp m (f i)) (comp n (f i))) :
 same P m n.
Proof.
 assert (C:forall x,live P x->cv m x=cv n x).
 { intros x V;apply G in V. induction V.
   - apply is_seed in H0 as [i [y [I [Y <-]]]]. exact (proj1 (W i I) _ Y).
   - eapply on_children; eauto using all_live. }
 split;auto. intros [u k|u k] V.
 - rewrite (i_edge M V),(i_edge N V), C by exact (proj1 V);auto.
 - apply (proj2 G) in V. apply is_hit in V as [i [j [I [Y E]]]].
   rewrite <- E. exact (proj2 (W i I) _ Y).
Qed.

Theorem gen_colim P f : weak P f -> generated P f -> colim P f.
Proof.
 intros W G;split;[exact W|]. intros H g m n _ [M U] [N V].
 eapply generated_joint_epi;[exact (proj1 (proj1 (proj1 W)))|exact (proj1 (proj2 (proj1 W)))|
      exact G|exact M|exact N|].
 intros i I. destruct (same_equiv (A i)) as [_ [S T]]. eapply T;[apply U;exact I|].
 apply S;apply V;exact I.
Qed.

Hypothesis Good : forall i, In i J -> object ar (A i).
Section Restrict.
Variable P:graph.
Variable f:family.
Variable keep:nat->bool.
Definition natural_edge j :=
 match j with Iedge x _ => keep x | _ => false end.
Definition receipts x :=
 nodup pin_eq (filter (fun j=> negb (natural_edge j) && (head P j =? x)) (hits f)).
Definition subgraph :=
 Graph (filter keep (verts P)) (label P) (args P) (fun x=>length (receipts x)).
Definition export_pin j :=
 match j with Iedge _ _=>j | Iroot x n=>nth n (receipts x) missing end.
Definition import_pin j :=
 if natural_edge j then j else Iroot (head P j) (locate j (receipts (head P j))).
Definition insert:cmap := (fun x=>x, export_pin).
Definition cut:cmap := (fun x=>x, import_pin).
Definition restricted i := comp cut (f i).
Hypothesis Base : cone P f.
Hypothesis Keep : forall x, keep x=true <-> reached P (seeds f) x.
Let O:object ar P := proj1 Base.
Let O1:graph_ok P := proj1 O.
Let F:arms P f := proj1 (proj2 Base).
Lemma receipt_spec x j : In j (receipts x) <->
 In j (hits f) /\ natural_edge j=false /\ head P j=x.
Proof. unfold receipts. rewrite nodup_In,filter_In,andb_true_iff,negb_true_iff,Nat.eqb_eq;tauto. Qed.
Lemma sub_live x : live subgraph x <-> reached P (seeds f) x.
Proof.
 change (In x (filter keep (verts P)) <-> reached P (seeds f) x). rewrite filter_In,Keep.
 split;[tauto|intros R;split;[exact (all_live O1 F R)|auto]].
Qed.
Lemma old_live x : live subgraph x -> live P x.
Proof. rewrite sub_live;apply (all_live O1 F). Qed.
Lemma sub_closed u x (U:live subgraph u) (V:In x (args P u)) : live subgraph x.
Proof. apply sub_live; apply (succ_from (x:=u));[apply sub_live;auto|auto]. Qed.
Lemma sub_good : graph_ok subgraph.
Proof.
 constructor.
 - apply NoDup_filter;apply (once O1).
 - intros u x U V;eapply sub_closed;eauto.
 - intros u a U E;exact (leaf O1 u (old_live _ U) E).
Qed.
Lemma hits_head j (JH:In j (hits f)) : live subgraph (head P j).
Proof.
 apply is_hit in JH as [i [q [I [V <-]]]].
 rewrite (i_commute (F i I) _ V). apply sub_live;apply seed;apply is_seed.
 exists i,(head (A i) q);split;auto. split;[apply (head_in (proj1 (Good i I)));exact V|auto].
Qed.
Lemma import_spec j (JH:In j (hits f)) :
  valid subgraph (import_pin j) /\ head subgraph (import_pin j)=head P j /\
  export_pin (import_pin j)=j.
Proof.
 unfold import_pin;destruct (natural_edge j) eqn:E.
 - destruct j as [u k|u k];[|discriminate].
   pose proof (hit_valid F _ JH) as [_ L].
   split;[split;[apply sub_live;apply Keep;exact E|exact L]|split;reflexivity].
 - assert (H:In j (receipts (head P j))) by (apply receipt_spec;auto).
   destruct (locate_back _ _ H) as [L Y].
   split;[split;[exact (hits_head _ JH)|exact L]|split;[reflexivity|exact Y]].
Qed.
Lemma export_spec j (V:valid subgraph j) :
  valid P (export_pin j) /\ head P (export_pin j)=head subgraph j /\
  import_pin (export_pin j)=j.
Proof.
 destruct j as [u k|u k];destruct V as [U L].
 - split;[split;[apply old_live;exact U|exact L]|].
   split;[reflexivity|]. apply sub_live in U;apply Keep in U.
   unfold import_pin;simpl;rewrite U;auto.
 - change (k<length (receipts u)) in L.
   assert (R:In (nth k (receipts u) missing) (receipts u)) by (apply nth_In;exact L).
   apply receipt_spec in R as [H [T B]].
   split;[exact (hit_valid F _ H)|split;[exact B|]].
   unfold import_pin, export_pin. rewrite T,B,locate_index;auto;apply NoDup_nodup.
Qed.

Lemma insert_arrow : arrow subgraph P insert.
Proof.
 constructor.
 - exact old_live.
 - intros x X;split;[reflexivity|].
   change (args P x=map (fun u=>u) (args P x));rewrite map_id;auto.
 - reflexivity.
 - intros j V;exact (proj1 (export_spec _ V)).
 - intros j V;exact (proj1 (proj2 (export_spec _ V))).
 - intros x y a X Y L R; exact (@sprouts_match P P O1 O1 x y a (old_live x X) (old_live y Y) L R).
Qed.
Lemma insert_strict : strict subgraph insert.
Proof.
 split.
 - intros x y _ _ H;exact H.
 - intros i j I V E. change (export_pin i=export_pin j) in E.
   rewrite <- (proj2 (proj2 (export_spec _ I))), E;exact (proj2 (proj2 (export_spec _ V))).
Qed.
Lemma sub_bisim x y (X:live subgraph x) (Y:live subgraph y) (B:bisim P P x y) :
   bisim subgraph subgraph x y.
Proof.
 set (R:=fun u v=>live subgraph u /\ live subgraph v /\ bisim P P u v).
 exists R. split;[|unfold R;auto].
 intros u v [U [V E]]. destruct (bisim_step E) as [_ [_ [C T]]].
 split;[exact U|]. split;[exact V|]. split;[exact C|].
 change (Forall2 R (args P u) (args P v)).
 assert (F1:forall w,In w (args P u)->live subgraph w) by (intros w Yw;exact (sub_closed u w U Yw)).
 assert (F2:forall w,In w (args P v)->live subgraph w) by (intros w Yw;exact (sub_closed v w V Yw)).
 clear C E. induction T;constructor.
 - unfold R;split;[apply F1;left;auto|split;[apply F2;left;auto|auto]].
 - apply IHT; intros;[apply F1|apply F2];right;auto.
Qed.
Lemma source_live i (I:In i J) x (V:live (A i) x) : live subgraph (cv (f i) x).
Proof. apply sub_live;apply seed;apply is_seed;exists i,x;auto. Qed.
Lemma source_pin i (I:In i J) j (V:valid (A i) j) : In (ci (f i) j) (hits f).
Proof. apply is_hit;exists i,j;auto. Qed.
Lemma restrict_arms : arms subgraph restricted.
Proof.
 intros i I;pose proof (F i I) as M.
 constructor.
 - apply (source_live _ I).
 - intros x X;exact (v_internal M X).
 - intros u k V. change (import_pin (ci (f i) (Iedge u k))=Iedge (cv (f i) u) k).
   pose proof (source_live i I u (proj1 V)) as U. apply sub_live in U;apply Keep in U.
   rewrite (i_edge M V);unfold import_pin;simpl;rewrite U;auto.
 - intros j V;exact (proj1 (import_spec _ (source_pin i I j V))).
 - intros j V;change (head subgraph (import_pin (ci (f i) j))=cv (f i) (head (A i) j)).
   rewrite (proj1 (proj2 (import_spec _ (source_pin i I j V)))).
   apply (i_commute M);auto.
 - intros x y a X Y L R;apply sub_bisim;[exact (source_live i I x X)|exact (source_live i I y Y)|].
   exact (@v_sprout _ _ _ M x y a X Y L R).
Qed.
Lemma sub_object : object ar subgraph.
Proof.
 split;[exact sub_good|]. split.
 - intros x a X E;exact (proj1 (proj2 O) x a (old_live x X) E).
 - intros x X;apply sub_live in X. inversion X as [t L|u v U V];subst.
   + apply is_seed in L as [i [t [I [Y B]]]]. subst x.
     destruct (proj2 (proj2 (Good i I)) t Y) as [U|[j [U W]]].
     * left;exact (int_map (restrict_arms i I) U).
     * right;exists (ci (restricted i) j). split;[apply (i_valid (restrict_arms i I));exact U|].
       rewrite (i_commute (restrict_arms i I) _ U),W;reflexivity.
   + right. apply In_nth with (d:=0) in V as [k [K E]].
     exists (Iedge u k). split;[split;[apply sub_live;exact U|exact K]|exact E].
Qed.

Lemma restrict_cone : cone subgraph restricted.
Proof.
 split;[exact sub_object|]. split;[exact restrict_arms|].
 intros i j a I S Z M. destruct (proj2 (proj2 Base) i j a I S Z M) as [Q R];split.
 - exact Q.
 - intros t T. exact (f_equal import_pin (R t T)).
Qed.
Lemma insert_med : med subgraph restricted P f insert.
Proof.
 split;[exact insert_arrow|].
 intros i I;split;[reflexivity|intros p V].
 exact (proj2 (proj2 (import_spec _ (source_pin i I p V)))).
Qed.
Lemma restrict_generated : generated subgraph restricted.
Proof.
 split.
 - intros x X;apply sub_live in X.
   change (reached subgraph (seeds f) x).
   induction X as [u M|u v L T IH];[apply seed;auto|exact (@succ_from subgraph (seeds f) u v T IH)].
 - intros v j [V L]. change (j<length (receipts v)) in L.
   assert (U: In (export_pin (Iroot v j)) (receipts v)) by (apply nth_In;exact L).
   apply receipt_spec in U as [R [_ E]]. apply is_hit in R as [i [p [I [Q B]]]].
   apply is_hit;exists i,p;split;auto. split;auto.
   change (import_pin (ci (f i) p)=Iroot v j);rewrite B.
   exact (proj2 (proj2 (export_spec (Iroot v j) (conj V L)))).
Qed.
Theorem restrict_colim (W:weak P f) : colim subgraph restricted.
Proof.
 apply gen_colim;[|exact restrict_generated]. split;[exact restrict_cone|].
 intros H g Z. destruct (proj2 W H g Z) as [m [M L]].
 exists (comp m insert);split;[exact (compose insert_arrow M)|].
 intros i I;split.
 - exact (proj1 (L i I)).
 - intros p V. change (ci m (export_pin (import_pin (ci (f i) p)))=ci (g i) p).
   rewrite (proj2 (proj2 (import_spec _ (source_pin i I p V)))).
   exact (proj2 (L i I) p V).
Qed.
Lemma restrict_retract (W:weak P f) : exists r,
  med P f subgraph restricted r /\ same subgraph (comp r insert) unitmap.
Proof.
 destruct (proj2 W subgraph restricted restrict_cone) as [r [R Q]].
 exists r;split;[split;auto|].
 eapply (proj2 (restrict_colim W)) with (g:=restricted);[exact restrict_cone| |].
 - split;[exact (compose insert_arrow R)|].
   intros i I;split;[exact (proj1 (Q i I))|].
   intros p V. change (ci r (export_pin (import_pin (ci (f i) p)))=ci (restricted i) p).
   rewrite (proj2 (proj2 (import_spec _ (source_pin i I p V)))).
   exact (proj2 (Q i I) p V).
 - split;[apply identity;exact sub_good|]. intros;split;reflexivity.
Qed.

Lemma colim_generation (C:colim P f) : generated P f.
Proof.
 destruct (restrict_retract (proj1 C)) as [r [[R Q] _]].
 assert (U:same P (comp insert r) unitmap).
 { eapply (proj2 C) with (g:=f);[exact Base| |].
   - split;[exact (compose R insert_arrow)|].
     intros i I;split;[exact (proj1 (Q i I))|].
     intros j V. change (export_pin (ci r (ci (f i) j))=ci (f i) j).
     specialize (Q i I). pose proof (proj2 Q j V) as T.
     change (ci r (ci (f i) j)=import_pin (ci (f i) j)) in T.
     rewrite T;exact (proj2 (proj2 (import_spec _ (source_pin i I j V)))).
   - split;[apply identity;exact O1|]. intros;split;reflexivity. }
 split.
 - intros x X. pose proof (proj1 U x X) as E; change (cv r x=x) in E.
   rewrite <- E;apply sub_live;exact (v_live R x X).
 - intros x j V. pose proof (proj2 U _ V) as E;change (export_pin (ci r (Iroot x j))=Iroot x j) in E.
   pose proof (i_valid R _ V) as M.
   destruct (ci r (Iroot x j)) as [w k|w k];[discriminate|].
   rewrite <- E. eapply (fun I=>proj1 (proj1 (receipt_spec w _) I)).
   + apply nth_In;exact (proj2 M).
Qed.
End Restrict.

Theorem canonical_retract P f (W:weak P f) :
 exists S g e r,
  colim S g /\ generated S g /\ med S g P f e /\ strict S e /\
  med P f S g r /\ same S (comp r e) unitmap /\
  (forall x, live S x <-> reached P (seeds f) x) /\
  (forall x, live S x -> cv e x=x).
Proof.
 pose proof (proj1 W) as B.
 destruct (reachable_set (obj_good (proj1 B)) (seed_live (proj1 (proj2 B)))) as [k [_ K]].
 destruct (@restrict_retract P f k B K W) as [r [R Q]].
 exists (subgraph P f k),(restricted P f k),(insert P f k),r.
 split;[exact (@restrict_colim P f k B K W)|].
 split;[exact (@restrict_generated P f k B K)|].
 split;[exact (@insert_med P f k B K)|].
 split;[exact (@insert_strict P f k B K)|].
 split;[exact R|]. split;[exact Q|].
 split;[exact (@sub_live P f k B K)|reflexivity].
Qed.
Theorem colimit_iff_generated P f :
 colim P f <-> weak P f /\ generated P f.
Proof.
 split.
 - intros C. split;[exact (proj1 C)|].
   pose proof (proj1 (proj1 C)) as B.
   destruct (reachable_set (obj_good (proj1 B)) (seed_live (proj1 (proj2 B)))) as [k [_ K]].
   exact (@colim_generation P f k B K C).
 - intros [W G];apply gen_colim;auto.
Qed.
Theorem weak_iff_strong :
  (exists P f, weak P f) <-> exists S g, colim S g.
Proof.
 split.
 - intros [P [f W]]. destruct (canonical_retract W) as [S [g [e [r [C _]]]]].
   exists S,g;auto.
 - intros [S [g [W _]]]. exists S,g;auto.
Qed.
End Diagrams.
