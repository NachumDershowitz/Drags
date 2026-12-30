(* Fixed-signature formulation with the carrier restriction explicit
   in all test conversions and in the generated congruence. *)
From Coq Require Import List.
Require Import Sharing ChurchRosser Indexed RootMaps Interface Frames Tests
 Protocol CutPlan Comparisons SmallTests Independent Separate89
 ExplicitMaps MappedCongruence Submission Sig89.
Set Implicit Arguments.

Section Ranked.
Variable ar:nat->nat.
Let s:=fixed_signature ar.
Definition ranked_copies t (A:piece->named) :=
 forall c b, In c (universe (sample t)) -> Wiring.Good ar (A (c,b)).
Definition ranked_pair (R:assertions) D E :=
 face D E /\ exists q,groups D q /\ forall t p A,
 family D q t -> NoDup (universe (sample t)) ->
 test_shape D q t -> private D E p -> copies D E t p A -> ranked_copies t A ->
 forall m,exact_mask D t p (universe (sample t)) m ->
 exists X Y,forms A (CutPlan.side false (universe (sample t))) X /\
   forms A (CutPlan.side true (universe (sample t))) Y /\
   Wiring.Good ar X /\ Wiring.Good ar Y /\ free m X /\ free m Y /\
   convert (typed s (fun P Q=>free m P /\ free m Q /\
           separate_link (instances R) m P Q)) X Y.

Lemma copies_ranked D E t p A (C:copies D E t p A)
 (X:within s D) (Y:within s E) : ranked_copies t A.
Proof.
 intros c b J. apply fixed_within. destruct b.
 - exact (slice_signature (proj2 (C _ J)) Y).
 - exact (slice_signature (proj1 (C _ J)) X).
Qed.
Lemma pair_test R (K:ranked ar R) (D E:named) (H:within s D) (J:within s E) :
 ranked_pair R D E <-> test R D E.
Proof.
 split;intros [F [q [G Test]]];split;auto;exists q;split;auto.
 - intros t p A T N L P C m M.
   destruct (Test t p A T N L P C (copies_ranked C H J) m M)
     as [X [Y [U [V [_ [_ [X0 [Y0 W]]]]]]]].
   exists X,Y. split;auto. split;auto. split;auto. split;auto.
   eapply convert_weaken;[|exact W]. intros x y [_ [_ B]];exact B.
 - intros t p A T N L P C _ m M.
   destruct (Test t p A T N L P C m M) as [X [Y [U [V W]]]].
   pose proof (test_endpoint false H J C U) as X0.
   pose proof (test_endpoint true H J C V) as Y0.
   apply separate_travel_iff in W.
   destruct (signature_travel (signature_instances (ranked_within K)) W X0)
     as [B [B' Z]].
   exists X,Y. split;auto. split;auto.
   split;[exact (proj1 (fixed_within ar X) X0)|].
   split;[exact (proj1 (fixed_within ar Y) Y0)|].
   split;auto. split;auto.
   eapply convert_weaken;[|exact Z]. intros a b [D1 [D2 [I [I' S]]]].
   split;auto. split;auto. split;auto. split;auto. destruct S as [L0|[L0 D0]];[left;auto|].
   right;split;auto. destruct L0 as [D3 [D4 [R1 K0]]].
   exists D3,D4;split;auto. apply common_context;exists a,b;split;auto.
   split;exists (fun x=>x);split;[split;[now rewrite map_id|intros;now rewrite map_id]|easy|
     split;[now rewrite map_id|intros;now rewrite map_id]|easy].
Qed.
Definition ranked_test (B R:assertions) :=
 forall D E,named_basis B D E -> ranked_pair R D E \/
 convert (typed s (separate_step (fun l r=>instances R l r /\ ranked_pair R l r))) D E.
Lemma ranked_premise B R (A:ranked ar B) (K:ranked ar R) :
 ranked_test B R -> equation_test B R.
Proof.
 intros T D E I. destruct (ranked_within A I) as [X Y].
 destruct (T _ _ I) as [Q|Q];[left;apply (proj1 (pair_test K D E X Y));auto|].
 right. eapply convert_weaken;[|exact Q].
 intros P P' [_ [_ [S|[L [U [[R1 W] J]]]]]];[left;auto|].
 right;exists L,U;split;auto. split;auto.
 destruct (signature_instances (ranked_within K) R1) as [H H'].
 exact (proj1 (pair_test K L U H H') W).
Qed.
Definition ranked_generated (B:assertions) D E eta :=
 root_map D E eta /\ Wiring.Good ar D /\ Wiring.Good ar E /\
 typed_generated s (named_basis B) D E.
Lemma basis_aligned B : aligned_equations (named_basis B).
Proof.
 intros D E [eta [H _]]. exact (root_alignment H).
Qed.
Lemma ranked_generated_iff B (A:ranked ar B) (D E:named) eta
 (X:Wiring.Good ar D) (Y:Wiring.Good ar E) :
 ranked_generated B D E eta <-> mapped_generated (named_basis B) D E eta.
Proof.
 rewrite (generated_iff (@basis_aligned B)). split.
 - intros [F [_ [_ T]]]. split;[exact (erase_generated T)|auto].
 - intros [T F]. split;auto. split;auto. split;auto.
   exact (proj2 (@generated_signature s _ (ranked_within A) D E T)
      (proj2 (fixed_within ar D) X)).
Qed.
Definition ranked_sound B R :=
 forall D E,instances R D E -> exists eta,ranked_generated B D E eta.
Lemma ranked_soundness B R (A:ranked ar B) : ranked_sound B R -> sound_variants B R.
Proof.
 intros S D E H. destruct (S _ _ H) as [eta T]. exists eta.
 exact (proj1 (@ranked_generated_iff B A D E eta (proj1 (proj2 T)) (proj1 (proj2 (proj2 T)))) T).
Qed.
Theorem ranked89 (B R:assertions) :
 ranked ar B -> ranked ar R -> fixed_confluence ar (instances R) ->
 ranked_test B R -> ranked_sound B R ->
 forall (D E:named) eta (M:fibre_map D E eta),
 Wiring.Good ar D -> Wiring.Good ar E ->
 (ranked_generated B D (carry D E M) eta <-> map_join (instances R) D (carry D E M) eta).
Proof.
 intros H K C T S D E eta M X Y.
 rewrite (@ranked_generated_iff B H D (carry D E M) eta X Y).
 exact (@fixed89 ar B R H K C (ranked_premise H K T) (ranked_soundness H S) D E eta M X Y).
Qed.
End Ranked.

(* The two presentations impose the same test and soundness conditions
   when the asserted equations and rules belong to the signature. *)
Theorem ranked_test_iff ar B R (A:ranked ar B) (K:ranked ar R) :
 ranked_test ar B R <-> equation_test B R.
Proof.
 split;[exact (ranked_premise A K)|].
 intros T D E I. destruct (ranked_within A I) as [X Y].
 destruct (T _ _ I) as [W|W];[left;exact (proj2 (@pair_test ar R K D E X Y) W)|].
 right. apply separate_convert_iff in W.
 assert (Z:respects (fixed_signature ar) (fun l r=>instances R l r /\ test R l r)).
 { intros l r [J _];exact (signature_instances (ranked_within K) J). }
 pose proof (proj1 (signature_conversion Z W X)) as W'.
 eapply convert_weaken;[|exact W']. intros U V [U0 [V0 H]]. split;auto. split;auto.
 apply separate_step_iff in H. destruct H as [S|[L [P [[J M] F]]]];[left;auto|].
 right;exists L,P;split;auto. split;auto.
 destruct (signature_instances (ranked_within K) J) as [L0 P0].
 exact (proj2 (@pair_test ar R K L P L0 P0) M).
Qed.
Theorem ranked_sound_iff ar B R (A:ranked ar B) (K:ranked ar R) :
 ranked_sound ar B R <-> sound_variants B R.
Proof.
 split;[exact (ranked_soundness A)|]. intros S D E I.
 destruct (S _ _ I) as [eta H]. exists eta.
 destruct (signature_instances (ranked_within K) I) as [X Y].
 apply fixed_within in X,Y. exact (proj2 (@ranked_generated_iff ar B A D E eta X Y) H).
Qed.
