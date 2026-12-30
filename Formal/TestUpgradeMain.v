(* End-to-end adequacy with a basis of witness-tested equations.
   Confluence is used only for the passage to joins. *)
From Coq Require Import List Arith Bool.
Require Import Sharing ChurchRosser Indexed Interface Frames BoundNames Protocol Sig89
 OccurrencePairing OccurrencePresent Occurrence89 OccurrenceCalculus
 FullCalculus FullRewriting FullSignature OccurrenceDecision DecideIndexed
 TestUpgradeTotal TestUpgradeWitness.
Set Implicit Arguments.

Definition checked A := witness_test (acting A) (instance A).
Definition protected_by_frames A := safe (acting A) (instance A).
Definition basis A (Q:Rel named) := forall D E,Q D E -> theory (checked A) D E.

Section Prefix.
Variable A:family.
Let L:=stages_local A false.
Let R:=@instance_variants A.

Lemma tested_safe D E : checked A D E -> protected_by_frames A D E.
Proof. exact (@witness_frames (acting A) L (instance A) R D E). Qed.
Lemma tests_equivalent D E :
 checked A D E <-> total_test (acting A) (instance A) D E.
Proof. split;[apply witness_total|apply total_witness;[exact L|exact R]]. Qed.
Lemma basis_from_individual Q :
 (forall D E,Q D E -> checked A D E) -> basis A Q.
Proof. intros H D E M. apply gen,H;auto. Qed.
Lemma safe_from_generators (Q:Rel named) :
 (forall D E,Q D E -> protected_by_frames A D E) ->
 forall D E, theory Q D E -> protected_by_frames A D E.
Proof.
 intros B D E H. induction H.
 - apply B;auto.
 - apply safe_index;auto.
 - apply safe_index,rename_index;auto.
 - apply safe_index,named_refl.
 - apply safe_sym;auto.
 - eapply safe_trans;eauto.
 - eapply close_product;eauto.
Qed.
Theorem checked_congruence_in_frames D E :
 theory (checked A) D E -> protected_by_frames A D E.
Proof. apply (safe_from_generators (@tested_safe)). Qed.
Lemma original_basis (Q:Rel named) : tests A Q -> basis A Q.
Proof.
 intros T D E H. destruct (T D E H) as [M|M].
 - apply gen. exact (original_witness L R M).
 - clear H. induction M;[apply refl|].
   eapply ChurchRosser.trans;[|exact IHM].
   assert (K:forall X Y, named_steps (acting A)
     (fun u v=>instance A u v /\ occurrence_test (acting A) (instance A) u v) X Y ->
     theory (checked A) X Y).
   { intros X Y [U|[l [r [p [q [[_ C] [J [I N]]]]]]]].
     - apply repr;auto.
     - eapply ChurchRosser.trans;[apply rename;exact I|].
       eapply ChurchRosser.trans;[|apply sym,rename;exact N].
       eapply ChurchRosser.context;[apply gen;exact (original_witness L R C)|].
       destruct J as [m P]. exists m;exact (forget_guard P). }
   destruct H;[|apply ChurchRosser.sym];apply K;auto.
Qed.

Variable Q:Rel named.
Lemma convert_sound (S:sound A Q) D E :
 convert (rewrite A) D E -> theory Q D E.
Proof.
 induction 1;[apply ChurchRosser.refl|].
 eapply ChurchRosser.trans;[|exact IHpath]. destruct H;[|apply ChurchRosser.sym];
    apply (link_sound S);auto.
Qed.
Lemma basis_frames (T:basis A Q) D E :
 theory Q D E -> protected_by_frames A D E.
Proof.
 apply safe_from_generators;intros X Y H.
 exact (checked_congruence_in_frames (T X Y H)).
Qed.
Lemma frame_conversion D E :
 protected_by_frames A D E -> convert (rewrite A) D E.
Proof. intros [_ P]. exact (P _ _ (unchanged D E)). Qed.
Lemma basis_conversion (T:basis A Q) D E :
 theory Q D E -> convert (rewrite A) D E.
Proof. intros H. apply frame_conversion,basis_frames;auto. Qed.

Theorem conversion_without_confluence (T:basis A Q) (S:sound A Q) D E :
 theory Q D E <-> convert (rewrite A) D E.
Proof. split;[apply basis_conversion|apply convert_sound];auto. Qed.
Theorem frames_without_confluence (T:basis A Q) (S:sound A Q) D E :
 theory Q D E <-> protected_by_frames A D E.
Proof. split;[apply basis_frames;auto|intro U;apply convert_sound,frame_conversion;auto]. Qed.
Theorem tested_closure_exact (T:basis A Q) (S:sound A Q) D E :
 theory Q D E <-> theory (checked A) D E.
Proof.
 split.
 - induction 1.
   + now apply T.
   + apply repr;auto.
   + apply rename;auto.
   + apply ChurchRosser.refl.
   + apply ChurchRosser.sym;auto.
   + eapply ChurchRosser.trans;eauto.
   + eapply ChurchRosser.context;eauto.
 - intro H. exact (convert_sound S (frame_conversion (checked_congruence_in_frames H))).
Qed.

Theorem total_completeness (C:confluent_at A) (T:basis A Q) D E :
 theory Q D E -> joins_at A D E.
Proof.
 intro H. destruct (proj1 (confluence_join (modulo_paths C) D E)
   (basis_conversion T H)) as [Z [U V]].
 exists Z,Z. split;auto. split;auto. apply named_refl.
Qed.
Theorem total_theorem92 (C:confluent_at A) (T:basis A Q) (S:sound A Q) D E :
 theory Q D E <-> joins_at A D E.
Proof.
 split;[apply total_completeness;auto|exact (@soundness93 A Q S D E)].
Qed.
Theorem signature_theorem92 s (D0:declared_in s A) (C:confluent_in s A)
 (T:basis A Q) (S:sound A Q) (D E:named) (W:within s D) :
 theory Q D E <-> joins_at A D E.
Proof.
 split;[|exact (@soundness93 A Q S D E)]. intro X.
 pose proof (proj1 (convert_in D0 (basis_conversion T X) W)) as V.
 destruct (proj1 (confluence_join (confluence_in D0 C) D E) V) as [Z [M N]].
 exists Z,Z. split;[exact (erase_path M)|]. split;[exact (erase_path N)|apply named_refl].
Qed.

Theorem ordered_decision_total (C:confluent_at A) (T:basis A Q) (S:sound A Q)
 nf (comp:computes_occurrences (acting A) (instance A) nf)
 D E xs ys (d:graph_ok D) (e:graph_ok E) (P:order_of D xs) (U:order_of E ys) :
 decide_ordered nf d e P U=true <->
 theory Q (OccurrencePresent.present d P) (OccurrencePresent.present e U).
Proof.
 destruct (comp D xs d P) as [H B],(comp E ys e U) as [F G].
 unfold decide_ordered. rewrite indexedb_spec,(total_theorem92 C T S).
 symmetry. exact (compare_closed C H F B G).
Qed.
End Prefix.
