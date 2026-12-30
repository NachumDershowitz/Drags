(* Section 7.4 with Definition 83 requiring full extensions.
   The physical rule constructor in FullCalculus binds every sprout of
   both patterns. Definition 77 still admits partial outer extensions. *)
From Coq Require Import List Arith Bool.
Require Import Sharing ChurchRosser Indexed Interface Frames BoundNames Protocol
 OccurrencePairing OccurrencePresent Occurrence89 OccurrenceCalculus
 OccurrenceDecision DecideIndexed.
Set Implicit Arguments.
Require Import FullCalculus.
Definition sound A Q := forall L R, instance A L R -> theory Q L R.

Section Proofs.
Variables (A:family) (Q:Rel named).
Let Tr:=theory Q.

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
Theorem soundness93 (S:sound A Q) X Y : joins_at A X Y -> theory Q X Y.
Proof.
 intros [P [T [U [V I]]]]. eapply ChurchRosser.trans;[exact (path_sound S U)|].
 eapply ChurchRosser.trans;[apply repr;exact I|apply sym;exact (path_sound S V)].
Qed.

Theorem theorem92 (C:confluent_at A) (T:tests A Q) (S:sound A Q) X Y :
 theory Q X Y <-> joins_at A X Y.
Proof. split;[apply FullCalculus.completeness91;auto|apply soundness93;auto]. Qed.
Theorem ordered92 (C:confluent_at A) (T:tests A Q) (S:sound A Q)
 D E xs ys (d:graph_ok D) (e:graph_ok E) (l:order_of D xs) (r:order_of E ys)
 (same_length:length xs=length ys) :
 theory Q (present d l) (present e r) <-> joins_at A (present d l) (present e r).
Proof. apply theorem92;auto. Qed.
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
 unfold decide_ordered. rewrite indexedb_spec,(theorem92 C T S).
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
