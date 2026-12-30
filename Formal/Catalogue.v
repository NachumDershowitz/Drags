(* One actual conversion for each realizable entry of the finite catalogue.
   A code need not have a realization, and conversion is not assumed decidable. *)
From Coq Require Import List Bool.
Require Import Sharing Indexed ChurchRosser Interface Frames Tests
 Protocol BoundNames CutPlan Comparisons SmallTests FiniteTests TrialNames TrialTransfer
 Submission Sig89 RankedSubmission.
Set Implicit Arguments.

Definition witness_conversion rules D t p A l :=
 exists m X Y,exact_mask D t p l m /\
  forms A (side false l) X /\ forms A (side true l) Y /\ travel rules m X Y.

Lemma one_mask rules D t p A l :
 witness_conversion rules D t p A l <-> comparison rules D t p A l.
Proof.
 split.
 - intros [m [X [Y [M [G [H [F [K W]]]]]]]] n N.
   assert (B:forall a,n a=m a).
   { intros a. apply eq_true_iff_eq. rewrite (M a),(N a);easy. }
   assert (C:forall Z,free m Z -> free n Z).
   { intros Z R x a U T. rewrite B. now apply (R x). }
   exists X,Y. split;auto. split;auto. split;auto. split;auto.
   eapply convert_weaken;[|exact W].
   intros U V [P [Q L]]. split;auto. split;auto.
   destruct L as [I|[R S]];[now left|]. right. split;auto.
   intros a Z. apply S. now rewrite <- B.
 - intros T. destruct (make_mask D t p l) as [m M].
   destruct (T _ M) as [X [Y [G [H W]]]]. exists m,X,Y. auto.
Qed.

Definition represents D E q k t p A :=
 family D q t /\ NoDup (universe (sample t)) /\ test_shape D q t /\
 private D E p /\ copies D E t p A /\ describe_test D q t=k.

Definition representative_test rules D E :=
 face D E /\ exists q,groups D q /\
  forall k,In k (test_catalogue D) ->
   (exists t p A,represents D E q k t p A) ->
    exists t p A,represents D E q k t p A /\
     witness_conversion rules D t p A (universe (sample t)).

Theorem one_representative rules (V:variants rules) D E :
 representative_test rules D E <-> passes_test rules D E.
Proof.
 rewrite <- small_iff. split;intros [F [q [G T]]];split;auto;exists q;split;auto.
 - intros u p' A' H U R Y N.
   pose proof (@finite_tests D q u H G U R) as K.
   assert (B:exists t p A,represents D E q (describe_test D q u) t p A).
   { exists u,p',A'. unfold represents. repeat (split;[assumption|]);reflexivity. }
   destruct (T _ K B) as [t [p [A [[_ [L [_ [X [M Z]]]]] W]]]].
   apply (@transfer_comparison rules V D E F q t p A q u p' A' L U X Y M N Z).
   now apply one_mask.
 - intros k _ [t [p [A B]]]. exists t,p,A. split;auto. apply one_mask.
   destruct B as [H [U [R [Y [N _]]]]]. now apply T.
Qed.

Corollary ranked_representatives ar R (K:ranked ar R) (D E:named)
 (X:Wiring.Good ar D) (Y:Wiring.Good ar E) :
 representative_test (instances R) D E <-> ranked_pair ar R D E.
Proof.
 rewrite (@one_representative _ (@closed_variants R)), <-test_equivalent. symmetry.
 apply pair_test;auto;apply fixed_within;auto.
Qed.
