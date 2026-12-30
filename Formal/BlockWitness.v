(* Lemma 91, support for one specified lost root. A single active
   attachment may witness several distinct names in its block. *)
From Coq Require Import List Arith Lia Bool.
Require Import Wiring Sharing Product Indexed Interface FiniteStages BlockLoads BlockStage.
Import ListNotations.
Set Implicit Arguments.

Lemma sum_source xs f : 0<vsum xs f -> exists x,In x xs /\ 0<f x.
Proof.
 induction xs as [|x xs IH];cbn [vsum];intro H;[lia|].
 destruct (Nat.eq_dec (f x) 0) as [E|N].
 - destruct (IH ltac:(lia)) as [z [X Y]]. exists z. split;[now right|auto].
 - exists x. split;[now left|lia].
Qed.
Lemma flow_witness G B z (A:chain_ok G B) (P:0<flow G B z) :
 exists x,In x (heads G) /\ ge B x z.
Proof.
 unfold flow,Wiring.pred,load in P.
 destruct (Nat.eq_dec (count_occ Nat.eq_dec (heads G) z) 0) as [N|N].
 - destruct (filter (anc G B z) (heads G)) as [|x xs] eqn:F;[simpl in P;lia|].
   assert (I:In x (filter (anc G B z) (heads G))) by (rewrite F;now left).
   apply filter_In in I as [I T]. exists x;split;auto;right.
   now apply (anc_iff z x A).
 - exists z. split;[apply (proj2 (count_occ_In Nat.eq_dec _ _));lia|now left].
Qed.
Theorem positive_witness L C G B (V:board) v w (A:board_ok L C G B)
 (N:keep B v=true) (P:0<block_load C G B V v w) :
 exists x z, In x (heads G) /\ live C z /\ B z=Some v /\ V z=Some w /\
              ge B x z /\ rho G B x=v.
Proof.
 pose proof (proj1 (proj1 (proj2 (proj2 A)))) as b.
 destruct (sum_source _ _ P) as [z [X T]].
 unfold slot in T. destruct (arrives B z v && arrives V z w) eqn:M;[|lia].
 apply andb_true_iff in M as [M O]. apply arrives_spec in M,O.
 destruct (flow_witness z b T) as [x [Y J]].
 exists x,z. split;auto. split;auto. split;auto. split;auto. split;auto.
 apply terminal_unique;auto;[right;eapply via;[exact J|now apply hit]|].
 now apply Sharing.keep_iff.
Qed.

(* The original edge belongs either to the input, where its head
   is a bound sprout, or to C, with head the first context sprout. *)
Lemma heads_operand L C G B x (A:board_ok L C G B)
 (l:graph_ok L) (c:graph_ok C) (X:In x (heads G)) :
 (In x (heads L) /\ live L x) \/ (In x (heads C) /\ live C x).
Proof.
 apply in_flat_map in X. destruct X as [p [P I]].
 destruct (part_cases (proj1 A) p P) as [J|J].
 - left. change (In x (args G p)) in I.
   rewrite <- (proj1 (proj2 (proj2 (whole_left (proj1 A) p J)))) in I.
   split;[apply in_flat_map;exists p;auto|exact (closed_args l p x J I)].
 - right. change (In x (args G p)) in I.
   rewrite <- (proj1 (proj2 (proj2 (whole_right (proj1 A) p J)))) in I.
   split;[apply in_flat_map;exists p;auto|exact (closed_args c p x J I)].
Qed.
Lemma source_active B x z v (X:ge B x z) (J:B z=Some v) : keep B x=false.
Proof.
 apply Wiring.keep_iff. destruct X as [->|X].
 - exists v;auto.
 - destruct (split_reach X) as [u [I _]]. exists u;auto.
Qed.
Theorem lost_position L R C G H B V a b v w
 (P:operation L R C G H B V a) (N:residual C G H B V a b)
 (X:keep B v=true) (Loss:mult b v w<mult a v w) :
 exists x z, ((In x (heads L) /\ live L x) \/ (In x (heads C) /\ live C x)) /\
              keep B x=false /\ live C z /\ B z=Some v /\ V z=Some w /\
              ge B x z /\ rho G B x=v.
Proof.
 pose proof (proj1 (@retain_counts _ _ _ _ _ _ _ N v w ltac:(lia))) as T.
 unfold remains in T. rewrite X in T.
 assert (R0:0<block_load C G B V v w) by lia.
 destruct (positive_witness V v w (left_board P) X R0)
   as [x [z [U [Y [Q [F [M J]]]]]]].
 exists x,z. split.
 - exact (heads_operand x (left_board P) (left_good P) (common_good P) U).
 - split;[exact (source_active M Q)|]. auto.
Qed.
