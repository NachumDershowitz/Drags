From Coq Require Import List Bool Arith Lia.
Require Import Sharing Category Matching Reconstruction PushoutPaths CategoryPlusColimit.
Import ListNotations.
Set Implicit Arguments.

(* A hit edge fixes its tail, even if this edge is the image of a root
   and no arm vertex maps to its tail. Joint epicity needs this extra
   set of generators. *)
Definition origin p := match p with Iedge u _ | Iroot u _=>u end.
Section Epic.
Variable ar:nat->nat.
Variable J:list nat.
Variable A:nat->graph.
Variable P:graph.
Variable f:family.
Hypothesis O:object ar P.
Hypothesis F:arms J A P f.
Let Q:graph_ok P := proj1 O.

Definition jointly_epic :=
 forall H m n, object ar H -> arrow P H m -> arrow P H n ->
   (forall i,In i J->same (A i) (comp m (f i)) (comp n (f i))) ->
   same P m n.
Definition starts := seeds J A f ++ map origin (hits J A f).
Definition determines :=
  (forall x,live P x ->reached P starts x) /\
  (forall x k,valid P (Iroot x k) -> In (Iroot x k) (hits J A f)).
Lemma starts_in : incl starts (verts P).
Proof.
 intros x X. apply in_app_iff in X as [U|V];[exact (seed_live F _ U)|].
 apply in_map_iff in V as [p [<- H]].
 pose proof (hit_valid F _ H) as T. destruct p;exact (proj1 T).
Qed.
Lemma starts_live x : reached P starts x -> live P x.
Proof.
 intros H. induction H;[apply starts_in;auto|eapply closed_args;eauto].
Qed.
Theorem determined_jointly_epic : determines -> jointly_epic.
Proof.
 intros [D Z] H m n _ M N W.
 assert (Pins:forall j,In j (hits J A f)->ci m j=ci n j).
 { intros j U. apply is_hit in U as [i [w [I [V <-]]]].
   exact (proj2 (W i I) w V). }
 assert (V:forall x,live P x->cv m x=cv n x).
 { intros x X;apply D in X; induction X as [x S|u v U T IH].
   - apply in_app_iff in S as [S|S].
     + apply is_seed in S as [i [y [I [Y <-]]]]. exact (proj1 (W i I) y Y).
     + apply in_map_iff in S as [j [<- E]].
       pose proof (Pins j E) as B. pose proof (hit_valid F _ E) as Y.
       destruct j as [u k|u k].
       * rewrite (i_edge M Y),(i_edge N Y) in B;inversion B;auto.
       * change (cv m (head P (Iroot u k))=cv n (head P (Iroot u k))). rewrite <- (i_commute M _ Y), <- (i_commute N _ Y), B;auto.
   - eapply on_children; eauto using starts_live. }
 split;auto. intros [x k|x k] I.
 - rewrite (i_edge M I),(i_edge N I),V by exact (proj1 I);auto.
 - apply Pins;auto.
Qed.
Section Twin.
Variable keep:nat->bool.
Hypothesis K:forall x,keep x=true <-> reached P starts x.
Definition tag (c x:nat) := if keep x then 0 else c.
Definition copy c x := at_level (tag c x) x.
Definition twin :=
 Graph (verts (lifted P 0 1)) (fun v=>label P (base v))
   (fun v=> map (copy (level v)) (args P (base v)))
   (fun v=> S (roots P (base v))).
Lemma view_live x : live twin x -> live P (base x).
Proof. exact (@project_live P 0 1 x). Qed.
Lemma at_copy c x (C:c<=1) (X:live P x) : live twin (copy c x).
Proof. unfold copy;apply (@lift_live P 0 1);[unfold tag;destruct (keep x);lia|exact X]. Qed.
Lemma level_le x : live twin x -> level x<=1.
Proof.
 intro X. change (live (lifted P 0 1) x) in X.
 unfold live,lifted,verts in X. cbn [Wiring.names] in X.
 rewrite nodup_In,in_flat_map in X. destruct X as [i [I B]].
 apply in_map_iff in B as [v [<- _]]. rewrite at_depth. apply in_seq in I;lia.
Qed.
Lemma twin_object : object ar twin.
Proof.
 split.
 - constructor.
   + exact (once (proj1 (lifted_obj 0 1 O))).
   + intros x y X Y. apply in_map_iff in Y as [u [<- U]].
     apply at_copy;[apply level_le;auto|eapply (closed_args Q);eauto using view_live].
   + intros x a X E. change (map (copy (level x)) (args P (base x))=[]).
     rewrite (leaf Q _ (view_live x X) E);auto.
 - split.
   + intros x a X E.
     change (length (map (copy (level x)) (args P (base x)))=ar a).
     rewrite length_map;exact (proj1 (proj2 O) _ a (view_live x X) E).
   + intros x X;right;exists (Iroot x 0);split;[split;[auto|simpl;lia]|auto].
Qed.

Definition clone_idx c x k :=
  if in_dec pin_eq (Iroot x k) (hits J A f) then k else k+c.
Definition clone_pin c j :=
 match j with
 | Iedge x k=>Iedge (copy c x) k
 | Iroot x k=>Iroot (copy c x) (clone_idx c x k)
 end.
Definition clone c:cmap := (copy c,clone_pin c).
Lemma at_copy_lbl c x : label twin (copy c x)=label P x.
Proof.
 change (label P (base (at_level (tag c x) x))=label P x);rewrite at_base;auto.
Qed.
Lemma at_copy_args c x (X:live P x) :
 args twin (copy c x)=map (copy c) (args P x).
Proof.
 change (map (copy (level (copy c x))) (args P (base (copy c x)))=map (copy c) (args P x)).
 change (base (copy c x)) with (base (at_level (tag c x) x)). rewrite at_base.
 change (map (copy (level (at_level (tag c x) x))) (args P x)=map (copy c) (args P x)).
 rewrite at_depth. apply map_ext_in. intros y Y. unfold copy,tag.
 destruct (keep x) eqn:E;[|reflexivity].
 assert (B:keep y=true) by (apply K;apply K in E;exact (@succ_from P starts x y E Y)).
 rewrite B;reflexivity.
Qed.
Lemma clone_arrow c (C:c<=1) : arrow P twin (clone c).
Proof.
 constructor.
 - intros x X;apply at_copy;auto.
 - intros x X;split;[apply at_copy_lbl|apply at_copy_args;exact (proj1 X)].
 - reflexivity.
 - intros [u k|u k] [U V];split;try (apply at_copy;auto).
   + change (k<length (args twin (copy c u))). rewrite at_copy_args,length_map;auto.
   + change (clone_idx c u k < S (roots P (base (at_level (tag c u) u)))).
     rewrite at_base;unfold clone_idx;destruct in_dec;lia.
 - intros [u k|u k] [U V];[|reflexivity].
   change (nth k (args twin (copy c u)) 0=copy c (nth k (args P u) 0)).
   rewrite at_copy_args by auto. rewrite <- (map_nth (copy c) (args P u) 0 k).
   apply nth_indep;rewrite length_map;auto.
 - intros u v a U V E L.
   apply (@sprouts_match twin twin (proj1 twin_object) (proj1 twin_object)
                   (copy c u) (copy c v) a).
   + apply at_copy;auto.
   + apply at_copy;auto.
   + rewrite at_copy_lbl;auto.
   + rewrite at_copy_lbl;auto.
Qed.
Lemma clone_agree i (I:In i J) :
 same (A i) (comp (clone 0) (f i)) (comp (clone 1) (f i)).
Proof.
 split.
 - intros x X.
   assert (E:keep (cv (f i) x)=true).
   { apply K;apply seed;apply in_or_app;left;apply is_seed;exists i,x;auto. }
   change (copy 0 (cv (f i) x)=copy 1 (cv (f i) x));unfold copy,tag;rewrite E;auto.
 - intros j V.
   assert (E:In (ci (f i) j) (hits J A f)) by (apply is_hit;exists i,j;auto).
   assert (B:keep (origin (ci (f i) j))=true).
   { apply K;apply seed;apply in_or_app;right;apply in_map;auto. }
   change (clone_pin 0 (ci (f i) j)=clone_pin 1 (ci (f i) j)).
   destruct (ci (f i) j) as [u k|u k];change (keep u=true) in B;
      unfold clone_pin,copy,tag;rewrite B;auto.
   unfold clone_idx;destruct in_dec;[auto|contradiction].
Qed.
Theorem twin_separates (E:jointly_epic) : determines.
Proof.
 destruct (E _ _ _ twin_object (clone_arrow (c:=0) ltac:(lia))
         (clone_arrow (c:=1) ltac:(lia)) clone_agree) as [U V].
 split.
 - intros x X. apply K. specialize (U x X).
   change (copy 0 x=copy 1 x) in U;unfold copy in U.
   apply (f_equal level) in U;rewrite !at_depth in U;unfold tag in U.
   destruct (keep x);auto;discriminate.
 - intros x k T; specialize (V _ T).
   change (Iroot (copy 0 x) (clone_idx 0 x k)=Iroot (copy 1 x) (clone_idx 1 x k)) in V.
   unfold clone_idx in V;destruct in_dec;[auto|]. inversion V;lia.
Qed.
End Twin.
Theorem joint_epimorphism_iff : jointly_epic <-> determines.
Proof.
 split.
 - intro E. destruct (reachable_set (obj_good O) starts_in) as [k [_ Z]].
   exact (@twin_separates k Z E).
 - apply determined_jointly_epic.
Qed.
End Epic.
Definition epi ar D G f :=
 forall H m n, object ar H -> arrow G H m -> arrow G H n ->
               same D (comp m f) (comp n f) -> same G m n.
Definition start D f := map (cv f) (verts D) ++ map origin (map (ci f) (pins D)).
Theorem epimorphism_iff ar D G f (O:object ar G) (F:arrow D G f) :
 epi ar D G f <->
 (forall x, live G x -> reached G (start D f) x) /\
 (forall x j,valid G (Iroot x j)->exists p,valid D p /\ is_root p /\ ci f p=Iroot x j).
Proof.
 assert (V:arms [0] (fun _=>D) G (fun _=>f)) by (intros i _;auto).
 pose proof (@joint_epimorphism_iff ar [0] (fun _=>D) G (fun _=>f) O V) as W.
 unfold jointly_epic,determines,starts,seeds,hits in W.
 cbn [flat_map] in W. rewrite !app_nil_r in W.
 unfold epi,start. split.
 - intros E. destruct (proj1 W) as [B C].
   + intros H m n X Y Z R;exact (E H m n X Y Z (R 0 (or_introl eq_refl))).
   + split;[exact B|]. intros x j T.
     specialize (C x j T). apply in_map_iff in C as [p [A P]];apply pins_spec in P.
     exists p;split;auto. split;[|exact A]. destruct p.
     * rewrite (i_edge F P) in A;discriminate.
     * exact I.
 - intros [U L] H m n X Y Z R.
   eapply (proj2 W);[|exact X|exact Y|exact Z|intros i _;exact R]. split;[auto|].
   intros x j T;destruct (L x j T) as [p [P [_ B]]].
   apply in_map_iff;exists p;split;[exact B|apply pins_spec;auto].
Qed.
