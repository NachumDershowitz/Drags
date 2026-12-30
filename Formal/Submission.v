(* The reviewed statement, with the convention on rule variants
   built into the rule set. An input assertion gives its whole-fibre map. *)
From Coq Require Import List.
Require Import Sharing ChurchRosser Indexed Interface Frames RootMaps Tests
 BoundNames Protocol CutPlan Comparisons SmallTests Complete Independent Separate89
 ExplicitMaps MappedCongruence Maps89.
Set Implicit Arguments.
Definition assertions := graph -> graph -> (nat->nat) -> Prop.
Definition named_basis (B:assertions) (D E:named) :=
 exists eta,root_map D E eta /\ B D E eta.
Inductive instances (R:assertions) : Rel named :=
| original D E : named_basis R D E -> instances R D E
| variant D E f : instances R D E -> (forall a b,f a=f b -> a=b) ->
    instances R (relnamed f D) (relnamed f E).
Lemma closed_variants R : variants (instances R).
Proof. intros D E f H K;now apply variant. Qed.
Lemma least_variants R (S:Rel named) (C:variants S)
 (H:forall D E,named_basis R D E -> S D E) :
 forall D E,instances R D E -> S D E.
Proof. induction 1;[apply H|apply C];auto. Qed.

Definition test (R:assertions) D E :=
 face D E /\ exists q,groups D q /\ forall t p A,
    family D q t -> NoDup (universe (sample t)) ->
    test_shape D q t -> private D E p -> copies D E t p A ->
    separate_comparison (instances R) D t p A (universe (sample t)).
Lemma test_equivalent R D E : test R D E <-> passes_test (instances R) D E.
Proof.
 rewrite <-small_iff. split;intros [F [q [Q T]]];split;auto;exists q;split;auto;
 intros t p A G N L P H;apply separate_comparison_iff;auto.
Qed.
Definition equation_test (B R:assertions) :=
 forall D E,named_basis B D E -> test R D E \/
 convert (separate_step (fun l r=>instances R l r /\ test R l r)) D E.
Lemma presented B R (T:equation_test B R) : presentation (instances R) (named_basis B).
Proof.
 intros D E H. destruct (T _ _ H) as [U|V].
 - left;apply test_equivalent;auto.
 - right;apply separate_convert_iff.
   eapply convert_weaken;[|exact V].
   intros P Q [I|[l [r [[A F] K]]]];[left;exact I|].
   right;exists l,r;split;auto. split;auto. now apply test_equivalent.
Qed.
Definition sound_variants (B R:assertions) :=
 forall L K,instances R L K -> exists eta,mapped_generated (named_basis B) L K eta.
Theorem completeness91 (B R:assertions) :
 map_confluence (instances R) -> equation_test B R ->
 forall D E eta,mapped_generated (named_basis B) D E eta ->
 map_join (instances R) D E eta.
Proof.
 intros C T. apply lemma91_maps;auto using closed_variants,presented.
Qed.
Theorem church_rosser89 (B R:assertions) :
 map_confluence (instances R) -> equation_test B R -> sound_variants B R ->
 forall (D E:named) eta (M:fibre_map D E eta),
 mapped_generated (named_basis B) D (carry D E M) eta <->
 map_join (instances R) D (carry D E M) eta.
Proof.
 intros C T S D E eta M.
 exact (@theorem89_explicit (named_basis B) (instances R) (@closed_variants R) C (presented T) S D E eta M).
Qed.
