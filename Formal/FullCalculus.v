(* Condition (0) restricts the physical step. The comparison with the
   ordinary theory still permits partial outer boards and arbitrary sums.
   The two theories below use exactly the same equations. *)
From Coq Require Import List Arith Bool Lia.
Require Import Sharing ChurchRosser Indexed Interface Frames Draw Stack BoundNames
 Protocol Reattach NamedWeakening OccurrenceStages OccurrenceFace OccurrenceRelabel
 OccurrencePresent OccurrencePairing BlockStage OrderBridge OccurrenceNumbers
 OccurrenceInner Occurrence89.
Set Implicit Arguments.

Require Import OccurrenceCalculus FullBalance.
Require OccurrenceMain.
Inductive atom (A:family) (empty_allowed:bool) : Occurrence89.operation :=
 | apply_board m L R C G H B V a b
   (use:A L R a) (TL:all_bound L B) (TR:all_bound R V)
   (O:BlockStage.operation L R C G H B V a) (N:BlockStage.residual C G H B V a b)
   (d:graph_ok L) (l:order_of L (map fst a))
   (e:graph_ok R) (u:order_of R (map snd a))
   (p:graph_ok (output G B)) (s:order_of (output G B) (map fst b))
   (q:graph_ok (output H V)) (t:order_of (output H V) (map snd b))
   f g (I:injection f) (J:injection g) :
   protected m (output G B) (output H V) ->
   atom A empty_allowed m (code d l I) (code e u I) (code p s J) (code q t J)
 | idle X Y : empty_allowed=true -> aligned X Y -> atom A empty_allowed inactive X Y X Y.

Lemma atom_description A t m L R D E (S:atom A t m L R D E) :
 aligned D E /\ (face L R -> inner_plan L R D E).
Proof.
 destruct S as [m L R C G H B V a b Use TL TR O N d l e u p s q t' f g I J M|X Y T U].
 - unfold code. split.
   + apply number_aligned,present_aligned,pair_orders;auto. exact (identified N).
   + intro F. apply number_face in F. apply (renumber_output J).
     apply (renumber_input I). exact (@physical_inner L R C G H B V a b O N d l e u p s q t' F).
 - split;auto. intro F. exists (identity_plan X). split;[apply identity_support|].
   split;apply unit_family;[reflexivity|apply identity_drawing,face_self|reflexivity|apply identity_drawing;exact F].
Qed.

Section Witnesses.
Variable spec:family.
Variable allow:bool.
Let seed:=atom spec allow.
Inductive stages : operation :=
 | physical m L R D E : seed m L R D E ->
      stages m L R D E
 | beside m L R D E K P Q :
      stages m L R D E -> free m K -> distinct_roots D K ->
      together D K P -> together E K Q -> stages m L R P Q
 | variables (m n:nat->bool) L R D E (f:nat->nat) :
      stages m L R D E -> (forall a b,f a=f b -> a=b) ->
      (forall a,m a=true -> f a=a) -> (forall a,m a=false -> n (f a)=false) ->
      stages n (relnamed f L) (relnamed f R) (relnamed f D) (relnamed f E)
 | ports L R D E P Q f zs :
      stages (remove_label f) L R D E -> cuttable f zs ->
      free (remove_label f) D -> free (remove_label f) E ->
      budget f D zs -> drawn f D P -> drawn f E Q ->
      stages (fun _=>false) L R P Q.

Theorem stage_description m L R D E (S:stages m L R D E) :
 aligned D E /\ (face L R -> inner_plan L R D E).
Proof.
 induction S as [m L R D E H
   |m L R D E K X Y H [I J] Z U B T
   |m n L R D E f H [I J] N U V
   |L R D E X Y f zs H [I J] T _ _ U B C].
 - exact (atom_description H).
 - destruct (sum_witness I U B T) as [P [Q [W [G F]]]].
   split.
   + destruct W as [Cx [A [A' [B1 [B2 [eta Ex]]]]]].
     exact (align_trans (proj1 (proj2 G))
       (align_trans (Indexed.residual Ex) (proj1 (proj2 (named_sym F))))).
   + intros M. eapply shift_outputs;[|exact G|exact F].
     exact (OccurrenceStages.combine M (J M) (old_plan (plan_interface M (J M)) W)).
 - split;[exact I|]. intros Y. apply (rename_inner f N). apply J.
   eapply reflect_face; eauto.
 - split;[exact (drawn_aligned B C)|]. intros M.
   exact (OccurrenceStages.combine M (J M) (port_plan T U B C)).
Qed.
Theorem stages_local : local_laws stages.
Proof.
 constructor.
 - intros. exact (proj1 (stage_description H)).
 - intros L R D E F [m A]. pose proof (proj2 (stage_description A) F) as T.
   split;[exact (plan_interface F T)|exact T].
 - intros rules V m D E K P Q [L [R [A B]]] F U G H.
   exists L,R. split;auto. exact (beside B F U G H).
 - intros rules V m n f I U Z D E [L [R [A B]]].
   exists (relnamed f L),(relnamed f R). split;[apply V;auto|].
   exact (variables n f B I U Z).
 - intros rules V f zs D E P Q T F G [L [R [A B]]] U H K.
   exists (fun _=>false),L,R. split;[auto|exact (ports B T F G U H K)].
Qed.

End Witnesses.

Definition acting (A:family) := stages A false.
Definition contexts := OccurrenceMain.contexts.
Definition theory Q := Occurrence89.generated contexts Q.
Definition rewrite A := Occurrence89.named_steps (acting A) (instance A).
Definition joins_at A := Occurrence89.named_joins (acting A) (instance A).
Definition confluent_at A := modulo_confluence renaming indexed (plug (acting A)) (instance A).
Definition tests A Q := presented (acting A) (instance A) Q.
(* With (0) a sum must be admitted separately. *)
Definition constrained : Occurrence89.operation :=
 fun m L R X Y => stages everything false m L R X Y \/
   (m=inactive /\ aligned L R /\ exists K,
       distinct_roots L K /\ together L K X /\ together R K Y).
Definition small Q := Occurrence89.generated constrained Q.
Definition sound A Q := forall L R, instance A L R -> small Q L R.

Lemma forget_guard A m L R X Y :
 acting A m L R X Y -> contexts m L R X Y.
Proof.
 unfold acting,contexts,OccurrenceMain.contexts.
 induction 1 as [m L R X Y E
   |m L R D E K P U S IH F T B J
   |m n L R D E f S IH K M N
   |L R D E P U f zs S IH C F T B H J].
 - apply OccurrenceCalculus.physical. destruct E as [m L R C G H B V a b use TL TR O N d l e u p s q t f g I J W|X Y F].
   + exact (@OccurrenceCalculus.apply_board everything true m L R C G H B V a b Logic.I O N d l e u p s q t f g I J W).
   + discriminate.
 - exact (OccurrenceCalculus.beside IH F T B J).
 - exact (OccurrenceCalculus.variables n f IH K M N).
 - exact (OccurrenceCalculus.ports IH C F T B H J).
Qed.

Lemma admit_full A m L R X Y :
 acting A m L R X Y -> stages everything false m L R X Y.
Proof.
 unfold acting.
 induction 1 as [m L R X Y E
   |m L R D E K P U S IH F T B J
   |m n L R D E f S IH K M N
   |L R D E P U f zs S IH C F T B H J].
 - apply physical. destruct E as [m L R C G H B V a b use TL TR O N d l e u p s q t f g I J W|X Y F].
   + exact (@apply_board everything false m L R C G H B V a b Logic.I TL TR O N d l e u p s q t f g I J W).
   + discriminate.
 - exact (beside IH F T B J).
 - exact (variables n f IH K M N).
 - exact (ports IH C F T B H J).
Qed.

Lemma small_in Q X Y : small Q X Y -> theory Q X Y.
Proof.
 induction 1.
 - apply gen;assumption.
 - apply repr;assumption.
 - apply rename;assumption.
 - apply refl.
 - apply sym;assumption.
 - eapply ChurchRosser.trans;eauto.
 - eapply ChurchRosser.context;[exact IHcong|].
   destruct H0 as [m [P|[_ [A [K [B [C D]]]]]]].
   + exists m. exact (forget_guard P).
   + exact (OccurrenceMain.sum_context A B C D).
Qed.

Section Proofs.
Variables (A:family) (Q:Rel named).
Let Op:=acting A.
Let Rules:=instance A.
Let Tr:=small Q.
Let R:=@instance_variants A.
Let L:=stages_local A false.
Let K:=OccurrenceCalculus.stages_local everything true.

Lemma link_sound (S:sound A Q) X Y : rewrite A X Y -> Tr X Y.
Proof.
 intros [I|[l [r [P [J [O [[m H] [U V]]]]]]]].
 - apply repr;auto.
 - eapply ChurchRosser.trans;[apply rename;exact U|].
   eapply ChurchRosser.trans;[|apply sym,rename;exact V].
   eapply ChurchRosser.context;[exact (S _ _ O)|exists m;left;exact (admit_full H)].
Qed.
Lemma path_sound (S:sound A Q) X Y : path (rewrite A) X Y -> Tr X Y.
Proof.
 induction 1;[apply refl|]. eapply ChurchRosser.trans;[exact (link_sound S H)|exact IHpath].
Qed.
Theorem soundness90 (S:sound A Q) X Y : joins_at A X Y -> small Q X Y.
Proof.
 intros [P [T [U [V I]]]]. eapply ChurchRosser.trans;[exact (path_sound S U)|].
 eapply ChurchRosser.trans;[apply repr;exact I|apply sym;exact (path_sound S V)].
Qed.

Lemma close_product D E X Y : safe Op Rules D E -> plug contexts D E X Y ->
 safe Op Rules X Y.
Proof.
 intros [I C] B. split;[exact (proj1 (describe K I B))|].
 intros P T W. destruct (compose_occurrences K I B W) as [U [V [G [M N]]]].
 exact (enclose M N (C _ _ G)).
Qed.
Theorem complete_frames (T:tests A Q) D E : theory Q D E -> safe Op Rules D E.
Proof.
 pose proof (occurrence_presentation T) as Test.
 induction 1.
 - destruct (Test _ _ H) as [F|P].
   + exact (tested_frames L R F).
   + exact (safe_path L R P).
 - apply safe_index;auto.
 - apply safe_index,rename_index;auto.
 - apply safe_index,named_refl.
 - apply safe_sym;auto.
 - eapply safe_trans;eauto.
 - eapply close_product;eauto.
Qed.
Theorem completeness91 (C:confluent_at A) (T:tests A Q) X Y :
 theory Q X Y -> joins_at A X Y.
Proof.
 intro U. pose proof (proj2 (complete_frames T U) X Y (unchanged X Y)) as P.
 destruct (proj1 (confluence_join (modulo_paths C) X Y) P) as [Z [M N]].
 exists Z,Z. split;auto. split;auto. apply named_refl.
Qed.
Theorem full_completeness (C:confluent_at A) (T:tests A Q) (S:sound A Q) X Y :
 (small Q X Y <-> joins_at A X Y) /\ (theory Q X Y <-> joins_at A X Y).
Proof.
 pose proof (@soundness90 S X Y) as F. pose proof (@completeness91 C T X Y) as H.
 pose proof (@small_in Q X Y) as I. tauto.
Qed.
End Proofs.
