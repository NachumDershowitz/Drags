(* Decision by normal forms modulo occurrence-indexed sharing.
   Comparing with a fixed matching requires one ordering on each side.
   The last theorem searches both orderings, hence all possible pairings.
   Normalization is a separate, explicit hypothesis. *)
From Coq Require Import List Arith Lia Bool Permutation.
Require Import Sharing Indexed ChurchRosser DecideIndexed OccurrencePairing
 OccurrencePresent OccurrenceOrders Occurrence89.
Set Implicit Arguments.

Definition class_closed (op:operation) (rules:Rel named) (P:named) :=
 forall Q,path (Occurrence89.named_steps op rules) P Q -> indexed P Q.

Definition class_normal (op:operation) (rules:Rel named) (P:named) :=
 forall X Y,indexed P X ->
 ~ exists L R U V,rules L R /\ Occurrence89.plug op L R U V /\
                 renaming X U /\ renaming Y V.

Lemma normal_closed op rules P (N:class_normal op rules P) :
 class_closed op rules P.
Proof.
 assert (A:forall X Y, path (Occurrence89.named_steps op rules) X Y ->
                   indexed P X -> indexed P Y).
 { intros X Y J. induction J as [x|x y z H K IH];intro S;[exact S|].
   apply IH. destruct H as [B|B];[exact (named_trans S B)|].
   exfalso. exact (N x y S B). }
 intros Q H. exact (A _ _ H (named_refl P)).
Qed.

Definition computes_at op rules (nf:named->named) (D:named) :=
 path (Occurrence89.named_steps op rules) D (nf D) /\
 class_closed op rules (nf D).
Definition computes_occurrences op rules (nf:named->named) :=
 forall D xs (d:graph_ok D) (L:order_of D xs),
   computes_at op rules nf (OccurrencePresent.present d L).

Lemma compare_closed op rules
 (C:modulo_confluence renaming indexed (Occurrence89.plug op) rules)
 D E P Q
 (U:path (Occurrence89.named_steps op rules) D P)
 (V:path (Occurrence89.named_steps op rules) E Q)
 (N:class_closed op rules P) (M:class_closed op rules Q) :
 Occurrence89.named_joins op rules D E <-> indexed P Q.
Proof.
 split;[|intro I;exists P,Q;auto].
 intros [X [Y [A [B K]]]].
 destruct (modulo_paths C U A) as [S [PS XS]].
 destruct (modulo_paths C V B) as [T [QT YT]].
 assert (XT:path (Occurrence89.named_steps op rules) X T).
 { eapply go;[left;exact K|exact YT]. }
 destruct (modulo_paths C XS XT) as [Z [SZ TZ]].
 exact (named_trans (N Z (chain PS SZ)) (named_sym (M Z (chain QT TZ)))).
Qed.

Definition decide_ordered (nf:named->named) {D E:graph} {xs ys:list nat}
 (d:graph_ok D) (e:graph_ok E) (L:order_of D xs) (R:order_of E ys) :=
 indexedb (nf (OccurrencePresent.present d L)) (nf (OccurrencePresent.present e R)).
Definition try_order (nf:named->named) {D E:graph}
 (d:graph_ok D) (e:graph_ok E) xs ys :=
 match order_dec D xs,order_dec E ys with
 | left L,left R=> (length xs =? length ys) && decide_ordered nf d e L R
 | _,_=>false
 end.
Definition search_orders (nf:named->named) {D E:graph} (d:graph_ok D) (e:graph_ok E) :=
 existsb (fun xs=>existsb (try_order nf d e xs) (orders (owners E))) (orders (owners D)).

Section Decision.
Variables (op:operation) (eqns rules:Rel named).
Hypotheses
 (laws:Occurrence89.local_laws op)
 (R0:BoundNames.variants rules)
 (C:modulo_confluence renaming indexed (Occurrence89.plug op) rules)
 (T:Occurrence89.presented op rules eqns)
 (S:forall l r,rules l r -> Occurrence89.generated op eqns l r).
Variable nf:named->named.
Hypothesis computes:computes_occurrences op rules nf.

Theorem ordered_decision D E xs ys (d:graph_ok D) (e:graph_ok E)
 (L:order_of D xs) (R:order_of E ys) :
 decide_ordered nf d e L R=true <->
 Occurrence89.generated op eqns (OccurrencePresent.present d L) (OccurrencePresent.present e R).
Proof.
 destruct (computes d L) as [A B],(computes e R) as [F G].
 unfold decide_ordered. rewrite indexedb_spec,(Occurrence89.occurrence89 laws R0 C T S).
 symmetry. exact (compare_closed C A F B G).
Qed.

Lemma change_witnesses D E xs ys (d:graph_ok D) (e:graph_ok E)
 (L L':order_of D xs) (R R':order_of E ys) :
 Occurrence89.generated op eqns (OccurrencePresent.present d L) (OccurrencePresent.present e R) ->
 Occurrence89.generated op eqns (OccurrencePresent.present d L') (OccurrencePresent.present e R').
Proof.
 intro H. eapply ChurchRosser.trans;[|eapply ChurchRosser.trans;[exact H|]].
 - apply ChurchRosser.repr,present_indexed,indexed_identity;auto.
 - apply ChurchRosser.repr,present_indexed,indexed_identity;auto.
Qed.

Theorem try_order_spec D E xs ys (d:graph_ok D) (e:graph_ok E) :
 try_order nf d e xs ys=true <->
 exists (L:order_of D xs) (R:order_of E ys),
   length xs=length ys /\
   Occurrence89.generated op eqns (OccurrencePresent.present d L) (OccurrencePresent.present e R).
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
   Occurrence89.generated op eqns (OccurrencePresent.present d L) (OccurrencePresent.present e R).
Proof.
 unfold search_orders. rewrite existsb_exists. split.
 - intros [xs [_ H]]. apply existsb_exists in H. destruct H as [ys [_ J]].
   exists xs,ys. now apply try_order_spec.
 - intros [xs [ys [L [R [A B]]]]]. exists xs. split;[apply orders_spec;exact L|].
   apply existsb_exists. exists ys. split;[apply orders_spec;exact R|].
   apply try_order_spec. exists L,R. auto.
Qed.
End Decision.
