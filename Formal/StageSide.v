(* One side of Lemma 87. The common H is specified pointwise. *)
From Coq Require Import List Arith Lia.
Require Import Wiring Sharing Sums Product CoherentStages ContextStage Indexed Interface FiniteStages.
Require Fresh.
Set Implicit Arguments.

Record staged L C K B W Z H X T U : Prop := {
 common_valid : valid Z H;
 residual_ok : board_ok L (output Z H) T U;
 stage_result : same_data X (output T U);
 stage_bind : forall x, live L x ->
    U x=option_map (resolve Z H) (join B W x);
 stage_from_C : forall z,live (output Z H) z -> live C z -> U z=B z;
 stage_from_K : forall z,live (output Z H) z -> live K z ->
     U z=W z /\ (forall x,W z=Some x -> live L x)
}.

Section One.
Context {L C K G J Z S:graph} {B W H:board}.
Hypotheses (l:graph_ok L) (c:graph_ok C) (k:graph_ok K)
 (z:graph_ok Z) (s:graph_ok S)
 (I:board_ok L C G B) (O:board_ok (output G B) K J W)
 (CK:beside C K Z) (GK:beside G K S)
 (fr:fresh_for G B K)
 (projH:forall x,H x=context_board C K B W x).

Let LC := proj1 I.
Let g := proj1 (proj2 I).
Let bv := proj1 (proj2 (proj2 I)).
Let bc := proj1 (proj2 (proj2 (proj2 I))).
Let bind := proj1 (proj2 (proj2 (proj2 (proj2 I)))).
Let attach := proj2 (proj2 (proj2 (proj2 (proj2 I)))).
Let PK := proj1 O.
Let j := proj1 (proj2 O).
Let wv := proj1 (proj2 (proj2 O)).
Let wc := proj1 (proj2 (proj2 (proj2 O))).
Let outer_bind := proj1 (proj2 (proj2 (proj2 (proj2 O)))).
Let outer_attach := proj2 (proj2 (proj2 (proj2 (proj2 O)))).
Let LZ := regroup_beside l z g s LC CK GK.
Let T := output S H.
Let U := Wiring.transport S H (join B W).
Let F := output Z H.
Lemma clear_K x : live K x -> B x=None.
Proof. exact (outside_free GK s (typed (proj1 bv)) x). Qed.
Lemma through_C x : live C x -> H x=(if keep B x then W x else None).
Proof. intro X. rewrite projH. now apply context_from_C. Qed.
Lemma through_K x : live K x -> H x=toward C (W x).
Proof.
 intro X. rewrite projH. unfold context_board.
 rewrite (proj2 (has_iff K x) X). destruct (has C x) eqn:Y;auto.
 apply has_iff in Y. contradiction (separate CK z x Y X).
Qed.
Lemma classification x y : H x=Some y ->
 (live C x /\ B x=None /\ W x=Some y /\ live K y) \/
 (live K x /\ W x=Some y /\ live C y).
Proof.
 intro J1. destruct (has C x) eqn:X.
 - apply has_iff in X. rewrite through_C in J1;auto.
   destruct (keep B x) eqn:N;[|discriminate].
   apply Sharing.keep_iff in N. left. repeat split;auto.
   apply (@outer_bind x y);auto. apply wire_live. split;[apply (whole_right LC x X)|auto].
 - assert (Y:live K x).
   { rewrite projH in J1. unfold context_board in J1. rewrite X in J1.
     apply has_iff. destruct (has K x);congruence. }
   right;split;auto. rewrite projH in J1.
   eapply context_from_E;[|exact Y|exact J1]. intros a A D. exact (separate CK z a D A).
Qed.
Lemma stages_sub : sub H (join B W).
Proof.
 intros x y A. unfold join. destruct (classification A) as [[_ [N [R _]]]|[X [R _]]].
 - now rewrite N.
 - now rewrite clear_K.
Qed.
Lemma common_legal : legal Z H.
Proof.
 intros x y A. destruct (classification A) as [[X [N [R Y]]]|[X [R Y]]].
 - pose proof (proj1 (whole_right LC _ X)) as GX.
   assert (D:live (output G B) x) by (apply wire_live;auto).
   destruct (proj1 (proj2 (typed (proj1 wv) x R))) as [a L1].
   split;[apply (whole_left CK x X)|]. split;[|apply (whole_right CK _ Y)].
   exists a. change (label J x=inr a) in L1. change (label Z x=inr a).
   rewrite <- (proj1 (proj2 (whole_left CK _ X))), (proj1 (proj2 (whole_right LC _ X))).
   rewrite <- (proj1 (proj2 (whole_left PK _ D))) in L1. exact L1.
 - destruct (proj1 (proj2 (typed (proj1 wv) x R))) as [a L1].
   split;[apply (whole_right CK x X)|]. split;[|apply (whole_left CK _ Y)].
   exists a. change (label Z x=inr a).
   rewrite <- (proj1 (proj2 (whole_right CK _ X))), (proj1 (proj2 (whole_right PK _ X)));exact L1.
Qed.
Lemma untouched_L x : live L x -> H x=None.
Proof. exact (outside_free (beside_flip LZ) s common_legal x). Qed.
Lemma stage_on_C x : live F x -> live C x -> U x=B x.
Proof.
 intros X A. apply wire_live in X. destruct X as [_ N].
 unfold U,transport,join. rewrite N. destruct (B x) as [t|] eqn:M.
 - simpl. now rewrite (unchanged S H t (untouched_L t (proj1 (@attach x t A M)))).
 - rewrite (through_C x A), (proj2 (Sharing.keep_iff _ _) M) in N. now rewrite N.
Qed.
Lemma K_attachment x y : live F x -> live K x -> W x=Some y -> rooted L y.
Proof.
 intros X A R. destruct (@outer_attach _ _ A R) as [Y Q]. apply wire_live in Y.
 destruct Y as [Y Y0]. destruct (part_cases LC y Y) as [L1|C1].
 - split;auto. change (0<roots G y-load G B y) in Q.
   rewrite (proj2 (proj2 (proj2 (whole_left LC _ L1))));lia.
 - apply wire_live in X. destruct X as [_ X]. rewrite (through_K x A),R in X.
   unfold toward in X. rewrite (proj2 (has_iff C y) C1) in X. discriminate.
Qed.
Lemma stage_on_K x : live F x -> live K x -> U x=W x.
Proof.
 intros X A. pose proof (proj2 (proj1 (wire_live _ _ _) X)) as N.
 unfold U,transport,join. rewrite N, (clear_K x A). destruct (W x) as [y|] eqn:M;auto.
 simpl. now rewrite (unchanged S H y (untouched_L y (proj1 (@K_attachment x y X A M)))).
Qed.

Lemma stage_on_L (h:valid Z H) (h':valid S H) x : live L x ->
 U x=option_map (resolve Z H) (join B W x).
Proof.
 intro X. unfold U,transport. rewrite untouched_L;auto.
 destruct (join B W x);simpl;auto. f_equal. exact (resolve_same (proj1 h') (proj1 h) _).
Qed.
Lemma bindings_out (h:valid Z H) (h':valid S H) x y :
 live L x -> U x=Some y -> live F y.
Proof.
 intros X Y. rewrite (stage_on_L h h' x X) in Y.
 assert (N:forall t,join B W x=Some t -> live Z t).
 { intros t M. destruct (join_inversion B W x M) as [R|[R R']].
   - apply (whole_left CK t (@bind x t X R)).
   - assert (X1:live (output G B) x).
     { apply wire_live;split;[apply (whole_left LC _ X)|auto]. }
     apply (whole_right CK t (@outer_bind x t X1 R')). }
 destruct (join B W x) as [t|] eqn:Q;inversion Y.
 apply rho_in;[apply h|apply N;auto].
Qed.
Lemma attachments_in x y : live F x -> U x=Some y -> rooted L y.
Proof.
 intros X Y. pose proof (proj1 (proj1 (wire_live _ _ _) X)) as A.
 destruct (part_cases CK x A) as [P|P].
 - rewrite (stage_on_C x X P) in Y. exact (@attach x y P Y).
 - rewrite (stage_on_K x X P) in Y. exact (@K_attachment x y X P Y).
Qed.
Theorem stage_side : staged L C K B W Z H (output J W) T U.
Proof.
 pose proof (proj1 (local_valid GK s k (typed (proj1 bv))) bv) as b.
 pose proof (local_coherence GK s k g bv b fr bc) as fc.
 pose proof (local_sum GK s k g bv b) as u.
 pose proof (output_ok s b) as o.
 destruct (change_order j o (sum_unique PK u) wv wc) as [V [C1 Z1]].
 destruct (ordered_restage s b V fc C1 stages_sub) as [h' [R [D M]]].
 pose proof (proj2 (local_valid (beside_flip LZ) s l common_legal) h') as h.
 pose proof (beside_flip (local_sum (beside_flip LZ) s l z h h')) as U1.
 constructor.
 - exact h.
 - split;[exact U1|]. split;[exact (output_ok s h')|].
   split;[exact R|]. split;[exact D|]. split;[exact (bindings_out h h')|exact attachments_in].
 - exact (data_trans Z1 M).
 - exact (stage_on_L h h').
 - exact stage_on_C.
 - intros x X A. split;[exact (stage_on_K x X A)|].
   intros y N. exact (proj1 (@K_attachment x y X A N)).
Qed.
End One.

Theorem choose_stage L C K G J Z B W H
 (l:graph_ok L) (c:graph_ok C) (k:graph_ok K) (z:graph_ok Z)
 (I:board_ok L C G B) (O:board_ok (output G B) K J W) (CK:beside C K Z)
 (N:forall x,live G x -> ~ live K x) (fr:fresh_for G B K)
 (projH:forall x,H x=context_board C K B W x) :
 exists T U,staged L C K B W Z H (output J W) T U.
Proof.
 destruct (combined_sum (proj1 (proj2 I)) k N) as [s GK].
 eexists. eexists. eapply stage_side;eauto.
Qed.
