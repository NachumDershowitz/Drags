(* The test may be stated using just the family being compared. *)
From Coq Require Import List Arith Lia.
Require Import Sharing Indexed ChurchRosser Interface Frames Tests Covers Protocol CutPlan Comparisons.
Import ListNotations.
Set Implicit Arguments.
Definition test_shape (D:named) q t :=
 let e:=sample t in let u:=universe e in
 match pos e with
 | []=>exists c,u=[c]
 | i::r=>
   let core:=fun b=> (forall c,In c b -> regular D q t c) /\
                        minimal (i::r) (hits e) b in
   core u \/ exists c b,u=c::b /\ core b
 end.
Definition small_test rules D E :=
 face D E /\ exists q,groups D q /\ forall t p A,
    family D q t -> NoDup (universe (sample t)) ->
    test_shape D q t -> private D E p -> copies D E t p A ->
    comparison rules D t p A (universe (sample t)).
Definition restrict t l :=
 let e:=sample t in
 {|sample:={|universe:=l;pos:=pos e;hits:=hits e;eligible:=[];change:=change e|};
   deleted:=deleted t; reserve:=reserve t;destination:=destination t|}.
Lemma restrict_family D q t l (F:family D q t) (I:incl l (universe (sample t))) :
 family D q (restrict t l).
Proof.
 constructor.
 - exact (position_set F).
 - exact (distinct_positions F).
 - exact (required_deletion F).
 - intros c C;exact (permitted F c (I _ C)).
 - intros c [].
 - intros c a i C. exact (@target_live D q t F c a i (I _ C)).
 - intros c i C. exact (@cover_test D q t F c i (I _ C)).
 - exact (unit_subfamily I (at_most_one F)).
Qed.
Lemma test_bound D q t (N:NoDup (universe (sample t))) (T:test_shape D q t) :
 length (universe (sample t)) <= S (length (pos (sample t))).
Proof.
 unfold test_shape in T. destruct (pos (sample t)) as [|i r].
 - destruct T as [c ->];auto.
 - destruct T as [[_ M]|[c [b [E [_ M]]]]].
   + exact (Nat.le_trans _ _ _ (minimal_size M N) (Nat.le_succ_diag_r _)).
   + rewrite E in N|-*. apply le_n_S. inversion N. apply (minimal_size M);auto.
Qed.
Theorem small_iff rules D E : small_test rules D E <-> passes_test rules D E.
Proof.
 split;intros [F [q [Q H]]];split;auto;exists q;split;auto.
 - intros t p A G N P C.
   assert (K:forall l, incl l (universe (sample t)) -> NoDup l ->
      test_shape D q (restrict t l) -> comparison rules D t p A l).
   { intros l I T L. exact (H (restrict t l) p A (restrict_family G I) T L P
      (fun c h=>C _ (I c h))). }
   unfold comparisons. unfold test_shape in K. cbn [restrict sample pos universe hits] in K.
   destruct (pos (sample t)) as [|i r].
   + intros c I. apply K.
     * intros x [<-|[]];auto.
     * constructor;[simpl;auto|constructor].
     * now exists c.
   + intros l I T R M _. split.
     * apply K;auto.
     * intros c X Y. apply K;[apply incl_cons;auto|constructor;auto|].
       right;exists c,l;auto.
 - intros t p A G N L P C. specialize (H t p A G N P C).
   unfold test_shape in L. unfold comparisons in H.
   destruct (pos (sample t)) as [|i r].
   + destruct L as [c E1]. rewrite E1. apply H. rewrite E1;now left.
   + destruct L as [[R M]|[c [b [E1 [R M]]]]].
     * exact (proj1 (H _ (incl_refl _) N R M (minimal_size M N))).
     * rewrite E1 in N|-*. inversion N as [|u v X Y];subst.
       assert (B:incl b (universe (sample t))) by (rewrite E1;intros x I;now right).
       apply (proj2 (H b B Y R M (minimal_size M Y)) c);auto. rewrite E1;now left.
Qed.
