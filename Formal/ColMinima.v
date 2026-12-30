(* Necessity of both size tests on a single fixed diagram.
   Arbitrary independent excesses of roots and vertices are possible. *)
Require Import ColBase ColSize ColExamples.
Import ListNotations.
Set Implicit Arguments.

Definition singleton (G:graph) := fun _ : nat=>G.
Definition one_arm (f:cmap) : family := fun _=>f.
Definition singleton_weak ar A P f :=
 weak ar [0] (singleton A) (given []) P (one_arm f).
Definition singleton_colim ar A P f :=
 colim ar [0] (singleton A) (given []) P (one_arm f).

Lemma single_cone ar A P f (p:object ar P) (F:arrow A P f) :
 cone ar [0] (singleton A) (given []) P (one_arm f).
Proof.
 split;auto. split;[intros i I;exact F|intros i j a I J D;contradiction].
Qed.

Lemma singleton_retraction ar A P f (a:object ar A) (p:object ar P) (F:arrow A P f) :
 singleton_weak ar A P f <-> exists r,arrow P A r /\ same A (comp r f) unitmap.
Proof.
 split.
 - intros [_ W]. destruct (W A (one_arm unitmap) (single_cone a (identity (proj1 a))))
    as [r [R C]]. exists r;split;[exact R|exact (C 0 (or_introl eq_refl))].
 - intros [r [R [V I]]]. split;[apply single_cone;auto|].
   intros H g [_ [G _]]. exists (comp (g 0) r).
   split;[exact (compose R (G 0 (or_introl eq_refl)))|].
   intros i [<-|[]]. split.
   + intros x X;exact (f_equal (cv (g 0)) (V x X)).
   + intros j J;exact (f_equal (ci (g 0)) (I j J)).
Qed.

Theorem identity_colimit ar A (a:object ar A) : singleton_colim ar A A unitmap.
Proof.
 pose proof (identity (proj1 a)) as I. split.
 - apply (proj2 (singleton_retraction a a I)). exists unitmap. split;auto.
   split;intros;reflexivity.
 - intros H g m n C [_ M] [_ N].
   destruct (M 0 (or_introl eq_refl)) as [X Y],(N 0 (or_introl eq_refl)) as [Z T].
   split;intros u U.
   + exact (eq_trans (X u U) (eq_sym (Z u U))).
   + exact (eq_trans (Y u U) (eq_sym (T u U))).
Qed.

(* Vertex 0 is the original constant.  The v extra vertices have no
   incident edges or roots.  All r additional roots point at 0. *)
Definition augmented (v r:nat) :=
 Graph (seq 0 (S v)) (fun _=>inl 1) (fun _=>[])
       (fun x=>match x with 0=>S r | _=>0 end).
Definition fold_back : cmap := (fun _=>0,fun _=>Iroot 0 0).

Lemma augmented_object v r : object unary (augmented v r).
Proof.
 split.
 - constructor;[apply seq_NoDup|intros x y X Y;contradiction|intros;discriminate].
 - split.
   + intros x a X L;inversion L;reflexivity.
   + intros x X;left;split;[exact X|exists 1;reflexivity].
Qed.

Lemma first_inclusion v r : arrow first (augmented v r) unitmap.
Proof.
 constructor.
 - intros x [<-|[]];now left.
 - intros;split;reflexivity.
 - reflexivity.
 - intros [x i|x i] [[<-|[]] B].
   + change (i<0) in B;lia.
   + split;[now left|]. change (i<1) in B. change (i<S r);lia.
 - intros [x i|x i] [[<-|[]] B];reflexivity.
 - intros;discriminate.
Qed.

Lemma fold_morphism v r : arrow (augmented v r) first fold_back.
Proof.
 constructor.
 - intros x X;now left.
 - intros;split;reflexivity.
 - intros x i [_ B];change (i<0) in B;lia.
 - intros p V;split;[now left|exact (Nat.lt_0_succ 0)].
 - reflexivity.
 - intros;discriminate.
Qed.
Lemma section_law : same first (comp fold_back unitmap) unitmap.
Proof.
 split.
 - intros x [<-|[]];reflexivity.
 - intros [x i|x i] [[<-|[]] B].
   + change (i<0) in B;lia.
   + change (i<1) in B;assert (i=0) by lia. subst;reflexivity.
Qed.
Theorem augmented_weak v r : singleton_weak unary first (augmented v r) unitmap.
Proof.
 apply (proj2 (singleton_retraction first_good (augmented_object v r) (first_inclusion v r))).
 exists fold_back;split;[apply fold_morphism|apply section_law].
Qed.

Lemma augmented_vertices v r : length (verts (augmented v r))=S v.
Proof. apply length_seq. Qed.
Lemma augmented_roots v r : length (rts (augmented v r))=S r.
Proof.
 assert (K:forall k,flat_map (rootrow (augmented v r)) (seq (S k) v)=[]).
 { assert (T:forall n k,flat_map (rootrow (augmented v r)) (seq (S k) n)=[]).
   { induction n as [|n IH];intros k;[reflexivity|exact (IH (S k))]. }
   exact (T v). }
 change (length (rootrow (augmented v r) 0 ++
          flat_map (rootrow (augmented v r)) (seq 1 v))=S r).
 rewrite K,app_nil_r. unfold rootrow. rewrite length_map,length_seq;reflexivity.
Qed.

Theorem augmented_universal v r :
 singleton_colim unary first (augmented v r) unitmap <-> v=0 /\ r=0.
Proof.
 pose proof (weak_exactly_minimal (identity_colimit first_good) (augmented_weak v r)) as T.
 rewrite augmented_vertices,augmented_roots in T.
 change (singleton_colim unary first (augmented v r) unitmap <-> S v=1 /\ S r=1) in T.
 rewrite T;lia.
Qed.

Theorem independent_excess v r :
 exists P f,
   singleton_weak unary first P f /\
   length (verts P)=length (verts first)+v /\ length (rts P)=length (rts first)+r /\
   (singleton_colim unary first P f <-> v=0 /\ r=0).
Proof.
 exists (augmented v r),unitmap. split;[apply augmented_weak|].
 split;[apply augmented_vertices|]. split;[apply augmented_roots|apply augmented_universal].
Qed.

Theorem vertices_alone_insufficient :
 exists P f,singleton_weak unary first P f /\
  (forall H g,singleton_weak unary first H g->length (verts P)<=length (verts H)) /\
  ~singleton_colim unary first P f.
Proof.
 exists (augmented 0 1),unitmap. split;[apply augmented_weak|]. split.
 - intros H g W;exact (weak_minimum (identity_colimit first_good) W).
 - rewrite augmented_universal;lia.
Qed.
Theorem roots_alone_insufficient :
 exists P f,singleton_weak unary first P f /\
  (forall H g,singleton_weak unary first H g->length (rts P)<=length (rts H)) /\
  ~singleton_colim unary first P f.
Proof.
 exists (augmented 1 0),unitmap. split;[apply augmented_weak|]. split.
 - intros H g W;exact (proj2 (weak_incidence_minimum (identity_colimit first_good) W)).
 - rewrite augmented_universal;lia.
Qed.
