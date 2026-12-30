(* The named presentation carries the given whole-fibre map. The
   end comparison explicitly uses beta o eta o alpha^{-1}. *)
Require Import Sharing ChurchRosser Indexed RootMaps BoundNames Comparisons
 ExplicitMaps MappedCongruence Complete.
Set Implicit Arguments.

Lemma presented_maps rules eqns (V:variants rules) (T:presentation rules eqns) :
 aligned_equations eqns.
Proof.
 intros D E H. assert (G:generated eqns D E) by (apply gen;exact H).
 exact (proj1 (proj1 (frame_closure V T G))).
Qed.

Theorem lemma91_maps (eqns rules:Rel named) :
 variants rules -> map_confluence rules -> presentation rules eqns ->
 forall D E f, mapped_generated eqns D E f -> map_join rules D E f.
Proof.
 intros V C T D E f G. destruct (generated_forget G) as [L F].
 apply (proj1 (join_iff rules F)).
 exact (@lemma91 eqns rules V (proj2 (confluence_maps rules) C) T D E L).
Qed.
Theorem theorem89_aligned (eqns rules:Rel named) :
 variants rules -> map_confluence rules -> presentation rules eqns ->
 (forall L R,rules L R -> generated eqns L R) ->
 forall D E f,root_map D E f ->
 (mapped_generated eqns D E f <-> map_join rules D E f).
Proof.
 intros V C T H D E f F. rewrite <- (join_iff rules F).
 rewrite (generated_iff (presented_maps V T)).
 rewrite (@theorem89 eqns rules V (proj2 (confluence_maps rules) C) T H D E).
 tauto.
Qed.
Theorem theorem89_maps (eqns rules:Rel named) :
 variants rules -> map_confluence rules -> presentation rules eqns ->
 (forall L R,rules L R -> generated eqns L R) ->
 forall (D E:named) f (B:fibre_map D E f),
 mapped_generated eqns D (carry D E B) f <-> map_join rules D (carry D E B) f.
Proof.
 intros V C T H D E f B. apply (@theorem89_aligned eqns rules V C T H);apply carry_map.
Qed.

(* Equivalently the soundness premise may also be supplied with maps. *)
Definition mapped_sound (eqns rules:Rel named) :=
 forall L R,rules L R -> exists eta,mapped_generated eqns L R eta.
Lemma soundness_maps eqns rules (V:variants rules) (T:presentation rules eqns) :
 mapped_sound eqns rules <-> (forall L R,rules L R -> generated eqns L R).
Proof.
 split.
 - intros H L R G. destruct (H L R G) as [eta B]. exact (proj1 (generated_forget B)).
 - intros H L R G. exact (generated_exists (presented_maps V T) (H L R G)).
Qed.
Corollary theorem89_explicit (eqns rules:Rel named)
 (V:variants rules) (C:map_confluence rules) (T:presentation rules eqns)
 (H:mapped_sound eqns rules) (D E:named) f (B:fibre_map D E f) :
 mapped_generated eqns D (carry D E B) f <-> map_join rules D (carry D E B) f.
Proof.
 exact (@theorem89_maps eqns rules V C T (proj1 (soundness_maps V T) H) D E f B).
Qed.
