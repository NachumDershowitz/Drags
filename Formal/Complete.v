(* Section 7.4. Direct construction, with no abstract frame or
   realization premise in the completeness theorem. *)
From Coq Require Import List Arith Bool.
Require Import Sharing Indexed ChurchRosser Interface Frames Draw Layout Tests
 Protocol BoundNames CutPlan Comparisons Composition Normalize Allocation
 MakeTrial MakeCopies AllCopies Reunion.
Set Implicit Arguments.
Definition safe rules := secure renaming indexed plug rules face framed.

Theorem tested_frames rules (R:variants rules) D E :
 passes_test rules D E -> safe rules D E.
Proof.
 intros [F [q [Q Pass]]]. split;[exact F|]. intros U V H.
 destruct (normalize F H) as [f [X [Y [S [B [C [P [P' K]]]]]]]].
 apply (enclose P P').
 pose proof (plan_sound B) as L.
 destruct (@allocate f D q L Q) as [l Alloc].
 destruct (@make_trial f q l D L S K Q Alloc)
     as [t [T [Family [Distinct [Sub [Unique Cover]]]]]].
 destruct (fresh_alphabet D E (outer_vars f l)) as [p [d [N [J O]]]].
 destruct (@make_copies f q l D E t p F L Q Alloc T Family) as [A Copies].
 destruct (make_mask D t p (universe (sample t))) as [m M].
 pose proof (Pass t p A Family Distinct N Copies) as Test.
 destruct (@family_travel rules D E q t p A m R Family Distinct Sub Unique Cover N Copies M Test)
     as [Z [W [G [I Path]]]].
 exact (@reunite rules f q l D E X Y t p m d A Z W R F B C Alloc T N J O M Copies G I Path).
Qed.
Section Closure.
Variable rules:Rel named.
Lemma safe_index D E : indexed D E -> safe rules D E.
Proof.
 intros S. split;[apply share_face;auto|]. intros P Q B.
 apply one_step;left;left. exact (frame_indexed S B).
Qed.
Lemma safe_sym D E : safe rules D E -> safe rules E D.
Proof.
 intros [I C];split;[now apply face_rev|].
 intros P Q B;apply conv_sym,C,frame_back;auto.
Qed.
Lemma safe_trans D E K : safe rules D E -> safe rules E K -> safe rules D K.
Proof.
 intros [I C] [J D1]. split;[exact (face_chain I J)|].
 intros P Q B. destruct (frame_interpolate I J B) as [T [G H]].
 eapply chain;[exact (C _ _ G)|exact (D1 _ _ H)].
Qed.
Lemma safe_context D E X Y : safe rules D E -> plug D E X Y -> safe rules X Y.
Proof.
 intros [I C] H. split;[exact (interface_products I H)|].
 intros P Q B. destruct (@composite D E X Y P Q I H B) as [U [V [G [M N]]]].
 exact (enclose M N (C _ _ G)).
Qed.
Hypothesis R:variants rules.
Lemma safe_link X Y :
 named_steps (fun l r=>rules l r /\ passes_test rules l r) X Y -> safe rules X Y.
Proof.
 intros [S|[l [r [u [v [[_ Test] [B [L H]]]]]]]];[apply safe_index;auto|].
 eapply safe_trans;[apply safe_index;exact (rename_index L)|].
 eapply safe_trans;[eapply safe_context;[exact (tested_frames R Test)|exact B]|].
 apply safe_sym,safe_index;exact (rename_index H).
Qed.
Lemma safe_path X Y :
 convert (named_steps (fun l r=>rules l r /\ passes_test rules l r)) X Y -> safe rules X Y.
Proof.
 induction 1;[apply safe_index,named_refl|]. eapply safe_trans;[|exact IHpath].
 destruct H;[|apply safe_sym];apply safe_link;auto.
Qed.
Variable eqns:Rel named.
Hypothesis T:presentation rules eqns.
Theorem frame_closure X Y : generated eqns X Y -> safe rules X Y.
Proof.
 induction 1.
 - destruct (@T _ _ H);[exact (tested_frames R H0)|exact (safe_path H0)].
 - apply safe_index;auto.
 - apply safe_index,rename_index;auto.
 - apply safe_index,named_refl.
 - apply safe_sym;auto.
 - eapply safe_trans;eauto.
 - eapply safe_context;eauto.
Qed.
Theorem completeness_conversion X Y : generated eqns X Y -> convert (named_steps rules) X Y.
Proof.
 intros G. exact (proj2 (frame_closure G) X Y (unchanged X Y)).
Qed.
End Closure.
Theorem lemma91 (eqns rules:Rel named) :
 variants rules -> modulo_confluence renaming indexed plug rules ->
 presentation rules eqns -> forall D E,generated eqns D E -> named_joins rules D E.
Proof.
 intros R C T D E G.
 destruct (proj1 (confluence_join (modulo_paths C) D E) (completeness_conversion R T G))
   as [Z [A B]]. exists Z,Z. split;auto. split;auto. apply named_refl.
Qed.
Theorem theorem89 (eqns rules:Rel named) :
 variants rules -> modulo_confluence renaming indexed plug rules ->
 presentation rules eqns ->
 (forall l r,rules l r -> generated eqns l r) ->
 forall D E,generated eqns D E <-> named_joins rules D E.
Proof.
 intros R C T S D E;split.
 - exact (@lemma91 eqns rules R C T D E).
 - exact (@soundness90 eqns rules S D E).
Qed.
