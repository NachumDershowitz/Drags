(* An effective decision procedure for a given root map.  The caller
   supplies any algorithm returning one member of a reachable normal
   class. It need not be canonical, nor return a path or its map. *)
Require Import ChurchRosser Indexed RootMaps ExplicitMaps Submission Sig89
 RankedSubmission Reviewed NormalClasses DecideIndexed.
Set Implicit Arguments.

Definition algorithm (ar:nat->nat) := forall D:named, Wiring.Good ar D -> named.
Definition computes_classes ar R (nf:algorithm ar) :=
 forall (D:named) (G:Wiring.Good ar D),
 path (named_steps (instances R)) D (nf D G) /\ class_normal (instances R) (nf D G).

(* Put the names of D on E before normalizing. The transported map is
   then read directly from the names of the returned representatives. *)
Definition decide_at ar (nf:algorithm ar) (D E:named) f (F:fibre_map D E f)
 (X:Wiring.Good ar D) (Y:Wiring.Good ar E) :=
 indexedb (nf D X) (nf (carry D E F) Y).
Arguments decide_at {ar} nf D E {f} F X Y.

Section Results.
Variable ar:nat->nat.
Variables B R:assertions.
Hypothesis equations:ranked ar B.
Hypothesis rules:ranked ar R.
Hypothesis confl:fixed_confluence ar (instances R).
Hypothesis tests:ranked_test ar B R.
Hypothesis sound:ranked_sound ar B R.

(* Explicitly records the orientation beta o eta o alpha^{-1}. *)
Theorem normal_form_criterion (D E P Q:named) eta (F:fibre_map D E eta)
 (X:Wiring.Good ar D) (Y:Wiring.Good ar E) alpha beta
 (A:walk (instances R) D P alpha) (T:walk (instances R) (carry D E F) Q beta)
 (U:class_normal (instances R) P) (V:class_normal (instances R) Q) :
 ranked_generated ar B D (carry D E F) eta <->
 mapped_sharing P Q (fun x => beta (eta (inverse D alpha x))).
Proof.
 rewrite (@Reviewed.theorem89 ar B R equations rules confl tests sound D E eta F X Y).
 exact (compare_paths rules confl (carry_map D E F) X A T
           (class_normal_closed U) (class_normal_closed V)).
Qed.

Variable nf:algorithm ar.
Hypothesis computes:computes_classes R nf.

Theorem decide_join_at (D E:named) eta (F:fibre_map D E eta)
 (X:Wiring.Good ar D) (Y:Wiring.Good ar E) :
 decide_at nf D E F X Y = true <-> map_join (instances R) D (carry D E F) eta.
Proof.
 destruct (@computes D X) as [J U],(@computes (carry D E F) Y) as [K V].
 destruct (path_map J) as [a A],(path_map K) as [b T].
 unfold decide_at. rewrite indexedb_spec.
 pose proof (carry_map D E F) as M.
 rewrite (mapped_iff (joining_map M (proj2 (walk_path A)) (proj2 (walk_path T)))).
 symmetry. exact (compare_paths rules confl M X A T (class_normal_closed U) (class_normal_closed V)).
Qed.

Theorem decide_at_spec (D E:named) eta (F:fibre_map D E eta)
 (X:Wiring.Good ar D) (Y:Wiring.Good ar E) :
 decide_at nf D E F X Y = true <-> ranked_generated ar B D (carry D E F) eta.
Proof.
 rewrite (decide_join_at D E F X Y).
 symmetry. exact (@Reviewed.theorem89 ar B R equations rules confl tests sound D E eta F X Y).
Qed.

Definition congruence_dec (D E:named) eta (F:fibre_map D E eta)
 (X:Wiring.Good ar D) (Y:Wiring.Good ar E) :
 {ranked_generated ar B D (carry D E F) eta} +
 {~ranked_generated ar B D (carry D E F) eta}.
Proof.
 pose proof (decide_at_spec D E F X Y) as T.
 destruct (decide_at nf D E F X Y).
 - left. apply T. reflexivity.
 - right. intros H. apply T in H. discriminate.
Defined.
End Results.
