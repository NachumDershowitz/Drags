(* Distinguish physical rule application from closure of equations
   under arbitrary contexts. A rule cannot be replaced by one with
   a different internal sharing pattern merely because it has the same
   indexed values. *)
From Coq Require Import List Arith Bool.
Require Import Sharing ChurchRosser Indexed Interface Frames BoundNames Protocol
 OccurrencePairing OccurrencePresent Occurrence89 OccurrenceCalculus
 OccurrenceDecision DecideIndexed.
Set Implicit Arguments.
Definition acting (A:family) := stages A false.
Definition contexts := stages everything true.
Definition theory Q := Occurrence89.generated contexts Q.
Definition rewrite A := Occurrence89.named_steps (acting A) (instance A).
Definition joins_at A := Occurrence89.named_joins (acting A) (instance A).
Definition confluent_at A := modulo_confluence renaming indexed (plug (acting A)) (instance A).
Definition tests A Q := presented (acting A) (instance A) Q.
Definition sound A Q := forall L R, instance A L R -> theory Q L R.

Lemma forget_guard A m L R X Y :
 acting A m L R X Y -> contexts m L R X Y.
Proof.
 unfold acting,contexts.
 induction 1 as [m L R X Y E
   |m L R D E K P U S IH F T B J
   |m n L R D E f S IH K M N
   |L R D E P U f zs S IH C F T B H J].
 - apply physical. destruct E as [m L R C G H B V a b use O N d l e u p s q t f g I J W|X Y F].
   + exact (@apply_board everything true m L R C G H B V a b Logic.I O N d l e u p s q t f g I J W).
   + discriminate.
 - exact (beside IH F T B J).
 - exact (variables n f IH K M N).
 - exact (ports IH C F T B H J).
Qed.

Theorem sum_context X Y K P Q :
 aligned X Y -> distinct_roots X K -> together X K P -> together Y K Q ->
 plug contexts X Y P Q.
Proof.
 intros A B C D. exists inactive. unfold contexts.
 eapply beside;[apply physical;apply idle;auto| |exact B|exact C|exact D].
 intros x a _ _;reflexivity.
Qed.
Theorem sum_congruence T X Y K P Q :
 theory T X Y -> aligned X Y -> distinct_roots X K ->
 together X K P -> together Y K Q -> theory T P Q.
Proof.
 intros M A B C D. eapply ChurchRosser.context;[exact M|exact (sum_context A B C D)].
Qed.
Section Proofs.
Variables (A:family) (Q:Rel named).
Let Op:=acting A.
Let Rules:=instance A.
Let Tr:=theory Q.
Let R:=@instance_variants A.
Let L:=stages_local A false.
Let K:=stages_local everything true.

Lemma link_sound (S:sound A Q) X Y : rewrite A X Y -> Tr X Y.
Proof.
 intros [I|[l [r [P [J [O [[m H] [U V]]]]]]]].
 - apply repr;auto.
 - eapply ChurchRosser.trans;[apply rename;exact U|].
   eapply ChurchRosser.trans;[|apply sym,rename;exact V].
   eapply ChurchRosser.context;[exact (S _ _ O)|exists m;exact (forget_guard H)].
Qed.
Lemma path_sound (S:sound A Q) X Y : path (rewrite A) X Y -> Tr X Y.
Proof.
 induction 1;[apply refl|]. eapply ChurchRosser.trans;[exact (link_sound S H)|exact IHpath].
Qed.
Theorem soundness90 (S:sound A Q) X Y : joins_at A X Y -> theory Q X Y.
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
Theorem theorem89 (C:confluent_at A) (T:tests A Q) (S:sound A Q) X Y :
 theory Q X Y <-> joins_at A X Y.
Proof. split;[apply completeness91;auto|apply soundness90;auto]. Qed.
Theorem ordered89 (C:confluent_at A) (T:tests A Q) (S:sound A Q)
 D E xs ys (d:graph_ok D) (e:graph_ok E) (l:order_of D xs) (r:order_of E ys)
 (same_length:length xs=length ys) :
 theory Q (present d l) (present e r) <-> joins_at A (present d l) (present e r).
Proof. apply theorem89;auto. Qed.
End Proofs.

Require Import OccurrenceOrders OccurrenceDecision.
Section Decision.
Variable spec:family.
Variable equations:Rel named.
Hypotheses (C:confluent_at spec) (T:tests spec equations) (S:sound spec equations).
Variable nf:named->named.
Hypothesis computes:computes_occurrences (acting spec) (instance spec) nf.

Theorem ordered_decision D E xs ys (d:graph_ok D) (e:graph_ok E)
 (L:order_of D xs) (R:order_of E ys) :
 decide_ordered nf d e L R=true <->
 theory equations (OccurrencePresent.present d L) (OccurrencePresent.present e R).
Proof.
 destruct (computes d L) as [A B],(computes e R) as [F G].
 unfold decide_ordered. rewrite indexedb_spec,(theorem89 C T S).
 symmetry. exact (compare_closed C A F B G).
Qed.

Lemma change_witnesses D E xs ys (d:graph_ok D) (e:graph_ok E)
 (L L':order_of D xs) (R R':order_of E ys) :
 theory equations (OccurrencePresent.present d L) (OccurrencePresent.present e R) ->
 theory equations (OccurrencePresent.present d L') (OccurrencePresent.present e R').
Proof.
 intro H. eapply ChurchRosser.trans;[|eapply ChurchRosser.trans;[exact H|]].
 - apply ChurchRosser.repr,present_indexed,indexed_identity;auto.
 - apply ChurchRosser.repr,present_indexed,indexed_identity;auto.
Qed.

Theorem try_order_spec D E xs ys (d:graph_ok D) (e:graph_ok E) :
 try_order nf d e xs ys=true <->
 exists (L:order_of D xs) (R:order_of E ys),
   length xs=length ys /\
   theory equations (OccurrencePresent.present d L) (OccurrencePresent.present e R).
Proof.
 unfold try_order. destruct (order_dec D xs) as [L|N], (order_dec E ys) as [R|M];
  try (split;[discriminate|intros [A [B _]];contradiction]).
 rewrite andb_true_iff,Nat.eqb_eq,ordered_decision.
 split.
 - intro H. exists L,R;auto.
 - intros [L' [R' [A B]]]. split;[exact A|eapply change_witnesses;exact B].
Qed.

Theorem some_bijection_decision D E (d:graph_ok D) (e:graph_ok E) :
 search_orders nf d e=true <->
 exists xs ys (L:order_of D xs) (R:order_of E ys),
   length xs=length ys /\
   theory equations (OccurrencePresent.present d L) (OccurrencePresent.present e R).
Proof.
 unfold search_orders. rewrite existsb_exists. split.
 - intros [xs [_ H]]. apply existsb_exists in H. destruct H as [ys [_ J]].
   exists xs,ys. now apply try_order_spec.
 - intros [xs [ys [L [R [A B]]]]]. exists xs. split;[apply orders_spec;exact L|].
   apply existsb_exists. exists ys. split;[apply orders_spec;exact R|].
   apply try_order_spec. exists L,R. auto.
Qed.
End Decision.
