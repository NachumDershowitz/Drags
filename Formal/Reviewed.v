(* Theorem 89, split at the hypotheses used in each direction.
   B and R supply equations and rules with their whole-fibre maps.
   The target carries the source names along the given map eta. *)
Require Import Sharing Indexed RootMaps ExplicitMaps Submission Sig89 RankedSubmission Sound90.
Set Implicit Arguments.
Section Fixed.
Variable ar:nat->nat.
Variables B R:assertions.
Hypothesis equations:ranked ar B.
Hypothesis rules:ranked ar R.
Theorem lemma90 :
 ranked_sound ar B R ->
 forall (D E:named) eta (M:fibre_map D E eta),
 Wiring.Good ar D -> Wiring.Good ar E ->
 map_join (instances R) D (carry D E M) eta ->
 ranked_generated ar B D (carry D E M) eta.
Proof.
 intros H D E eta M X Y J.
 apply (proj2 (@ranked_generated_iff ar B equations D (carry D E M) eta X Y)).
 exact (@soundness_for_map B R (ranked_soundness equations H) D E eta M J).
Qed.
Theorem lemma91 :
 fixed_confluence ar (instances R) -> ranked_test ar B R ->
 forall (D E:named) eta (M:fibre_map D E eta),
 Wiring.Good ar D -> Wiring.Good ar E ->
 ranked_generated ar B D (carry D E M) eta ->
 map_join (instances R) D (carry D E M) eta.
Proof.
 intros C T D E eta M X Y G.
 refine (@signature91 (fixed_signature ar) B R (ranked_within rules) _
   (ranked_premise equations rules T) D (carry D E M) eta
   (proj2 (fixed_within ar D) X) _).
 - intros U P Q a b H. exact (C U P Q a b (proj1 (fixed_within ar U) H)).
 - exact (proj1 (@ranked_generated_iff ar B equations D (carry D E M) eta X Y) G).
Qed.

Theorem theorem89 :
 fixed_confluence ar (instances R) -> ranked_test ar B R -> ranked_sound ar B R ->
 forall (D E:named) eta (M:fibre_map D E eta),
 Wiring.Good ar D -> Wiring.Good ar E ->
 (ranked_generated ar B D (carry D E M) eta <->
  map_join (instances R) D (carry D E M) eta).
Proof.
 intros C T S D E eta M X Y. split.
 - exact (@lemma91 C T D E eta M X Y).
 - exact (@lemma90 S D E eta M X Y).
Qed.
End Fixed.
