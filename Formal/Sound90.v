(* Soundness needs neither confluence nor a test of the equations. *)
Require Import Sharing Indexed ChurchRosser RootMaps ExplicitMaps MappedCongruence Submission.
Set Implicit Arguments.
Lemma basis_maps B : aligned_equations (named_basis B).
Proof.
 intros D E [f [F _]]. exact (root_alignment F).
Qed.
Lemma basis_complete (B:assertions) (D E:named) f (M:fibre_map D E f) :
 B (graph_of D) (graph_of E) f -> named_basis B D (carry D E M).
Proof. intro A. exists f;split;[exact (carry_map D E M)|exact A]. Qed.
Theorem soundness90 (B R:assertions) (S:sound_variants B R) D E eta (F:root_map D E eta) :
 map_join (instances R) D E eta -> mapped_generated (named_basis B) D E eta.
Proof.
 intros J. apply (generated_iff (@basis_maps B)). split;auto.
 eapply Indexed.soundness90;[|exact (proj2 (join_iff (instances R) F) J)].
 intros L K I. destruct (@S L K I) as [f G]. exact (proj1 (generated_forget G)).
Qed.
Corollary soundness_for_map (B R:assertions) (S:sound_variants B R)
 (D E:named) eta (M:fibre_map D E eta) :
 map_join (instances R) D (carry D E M) eta ->
 mapped_generated (named_basis B) D (carry D E M) eta.
Proof. apply soundness90;[exact S|apply carry_map]. Qed.
