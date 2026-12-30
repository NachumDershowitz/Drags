(* A finite, separating cocone even when forced values have cycles.
   At an open old vertex, it is safe to re-use existing representatives
   for the existential problem. Only universality needs fresh children. *)
Require Import ColBase ColFactor.
Import ListNotations.
Set Implicit Arguments.

Lemma equal_classes {X:Type} (t:X->nat) (xs ys:list X)
 (F:map t xs=map t ys) : Forall2 (fun x y=>t x=t y) xs ys.
Proof.
 revert ys F. induction xs as [|x xs IH];intros [|y ys] F;cbn in F;try discriminate;auto.
 inversion F. constructor;auto.
Qed.
Definition fresh_leaves Q := forall x y a,live Q x->live Q y->
 label Q x=inr a->label Q y=inr a->x=y.
Definition painted Q (c:nat->nat) P (t:nat->nat) :=
 forall x,live P x->live Q (t x) /\ label P x=label Q (t x) /\
  map t (args P x)=map c (args Q (t x)).
Lemma color_bisim Q c P t (G:graph_ok P) (L:painted Q c P t)
 x y (X:live P x) (Y:live P y) (B:t x=t y) : bisim P P x y.
Proof.
 exists (fun i j=>live P i /\ live P j /\ t i=t j). split;[|auto].
 intros a b [A [D J]]. destruct (L a A) as [_ [E F]],(L b D) as [_ [U V]].
 split;auto. split;auto. split;[congruence|].
 assert (W:map t (args P a)=map t (args P b)) by congruence.
 pose proof (equal_classes t _ _ W) as K.
 assert (I:forall u,In u (args P a)->live P u) by (intro;exact (closed_args G _ _ A)).
 assert (N:forall v,In v (args P b)->live P v) by (intro;exact (closed_args G _ _ D)).
 clear - K I N. induction K;constructor;cbn in *;auto.
Qed.
Lemma painted_rank ar Q c P t (U:object ar Q) (L:painted Q c P t) : ranked ar P.
Proof.
 intros x a X J. destruct (L _ X) as [Y [E F]]. rewrite E in J.
 rewrite <- (proj1 (proj2 U) _ _ Y J),<- (length_map t (args P x)),F,length_map;auto.
Qed.
Lemma promotes Q P f (H:graph_ok P) (S:fresh_leaves Q) (F:rigid Q P f) : arrow Q P f.
Proof.
 destruct F. constructor;auto. intros x y a X Y B D.
 pose proof (S x y a X Y B D). subst;apply bisim_refl;auto.
Qed.
Lemma painted_good ar Q c P t (U:object ar Q) (L:painted Q c P t)
 (N:NoDup (verts P)) (B:forall x y,live P x->In y (args P x)->live P y) :
 graph_ok P.
Proof.
 constructor;auto. intros x a X D. destruct (L x X) as [I [K F]].
 rewrite K in D. rewrite (leaf (proj1 U) _ I D) in F.
 destruct (args P x);[reflexivity|discriminate].
Qed.

Section Compact.
Context {ar Q E c} (O:object ar Q) (V:equations Q E) (C:classes ar Q E c).
Definition filled_args x :=
 match label Q x with
 | inl _=>args Q x
 | inr _=>map c (args Q (c x))
 end.
Definition compact := Graph (verts Q) (fun x=>label Q (c x)) filled_args (roots Q).
Let d:=proj1 O.
Lemma compact_closed x y (X:live compact x) (Y:In y (args compact x)) : live compact y.
Proof.
 change (In y (filled_args x)) in Y. change (live Q y).
 unfold filled_args in Y. destruct (label Q x).
 - exact (closed_args d _ _ X Y).
 - apply in_map_iff in Y as [z [<- J]]. apply (c_live C).
   exact (closed_args d _ _ (c_live C _ X) J).
Qed.
Lemma compact_paint : painted Q c compact c.
Proof.
 intros x X. split;[apply (c_live C);exact X|]. split;[reflexivity|].
 change (map c (filled_args x)=map c (args Q (c x))). unfold filled_args.
 destruct (label Q x) eqn:L.
 - symmetry;exact (proj2 (c_op C (conj X (ex_intro _ n L)))).
 - rewrite map_map. apply map_ext_in. intros y Y. apply (c_id C).
   exact (closed_args d _ _ (c_live C _ X) Y).
Qed.
Lemma compact_good : graph_ok compact.
Proof. exact (painted_good O compact_paint (once d) compact_closed). Qed.
Lemma compact_rigid : rigid Q compact unitmap.
Proof.
 constructor.
 - exact (fun x X=>X).
 - intros x X. change (label Q (c x)=label Q x /\ filled_args x=map (fun i=>i) (args Q x)).
   split;[exact (proj1 (c_op C X))|]. destruct X as [_ [a L]]. unfold filled_args;rewrite L,map_id;auto.
 - reflexivity.
 - intros [x i|x i] Z;[|exact Z]. destruct (edge_int d Z) as [_ [a L]].
   change (live Q x /\ i<length (filled_args x)). unfold filled_args;rewrite L;exact Z.
 - intros [x i|x i] Z;[|reflexivity]. destruct (edge_int d Z) as [_ [a L]].
   change (nth i (filled_args x) 0=nth i (args Q x) 0). unfold filled_args;rewrite L;auto.
Qed.
Lemma compact_object : object ar compact.
Proof.
 split;[apply compact_good|]. split;[exact (painted_rank O compact_paint)|].
 intros x X. destruct (proj2 (proj2 O) _ X) as [U|[j [J T]]].
 - left. split;auto. change (exists a,label Q (c x)=inl a).
   rewrite (proj1 (c_op C U)). exact (proj2 U).
 - right. exists (ci unitmap j);split;[exact (rp compact_rigid _ J)|].
   rewrite (rh compact_rigid _ J),T;auto.
Qed.
Lemma compact_respects : respects E compact unitmap.
Proof.
 intros x y I. destruct (V _ _ I) as [X Y].
 exact (color_bisim compact_good compact_paint x y X Y (c_eq C x y I)).
Qed.

Lemma simulate H m (Z:object ar H) (M:arrow Q H m) (R:respects E H m) :
 paths_into (Tgraph Q c) H
   (fun t y=>live Q t /\ bisim H H (cv m t) y).
Proof.
 intros t y [X B]. destruct (bisim_step B) as [_ [Y [_ W]]]. split;auto.
 intros v J. apply in_map_iff in J as [u [<- U]].
 pose proof (child_vertex _ _ d X U) as T.
 rewrite (proj2 (v_internal M T)) in W.
 destruct (paired_member W _ (in_map (cv m) _ _ U)) as [w [K D]].
 pose proof (closed_args d _ _ X U) as I.
 exists w;split;auto. split;[apply (c_live C);auto|].
 eapply bisim_trans;[apply bisim_sym;exact (c_force C Z M R u I)|exact D].
Qed.
End Compact.
