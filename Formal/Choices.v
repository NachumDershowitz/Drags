From Coq Require Import List Arith Bool Lia.
Require Import Sharing Indexed Interface Frames Draw Single Stack
 Inner OccurrencePairing OccurrencePresent OccurrenceTrace OccurrenceSound
 BlockLoads BlockStage Joint BlockWitness Keys Rows RowPlan BlockTerminal.
Import ListNotations.
Set Implicit Arguments.
Section Choose.
Context {L R C G H:graph} {B V:board} {a:pairs}.
Variable O:BlockStage.operation L R C G H B V a.
Variable F:occurrence_face L R (map fst a) (map snd a).
Lemma defaults : exists r,@correct L R C G H B V a r.
Proof.
 destruct (@select_finite address (inl 0) (verts C) (ctx_ok_at a C G H B V)
    (@ctx_any _ _ _ _ _ _ _ _ O F)) as [f P].
 assert (Q:forall l,In l (relevant L B) -> exists t,input_ok_at L R a C G H B V l t).
 { intros l I. apply (@var_any _ _ _ _ _ _ _ _ O F). exact (proj1 (relevant_spec l (left_board O)) I). }
 destruct (select_finite (inl 0) (relevant L B) (input_ok_at L R a C G H B V) Q) as [g T].
 exists (f,g). split;[exact P|]. intros l K. apply T,(relevant_spec l (left_board O)),K.
Qed.

Lemma needed_dec n : {@row_needed C G B V a n}+{~@row_needed C G B V a n}.
Proof.
 unfold row_needed. destruct (nth_error a n) as [[v w]|] eqn:N.
 - destruct (keep B v) eqn:E,(lt_dec 0 (block_load C G B V v w)).
   + left;exists v,w;auto.
   + right. intros [x [y [J [_ U]]]]. inversion J;subst;lia.
   + right. intros [x [y [J [U _]]]]. inversion J;subst;congruence.
   + right. intros [x [y [J [U _]]]]. inversion J;subst;congruence.
 - right;intros [u [w [X _]]];discriminate.
Qed.

Lemma choose_row n : exists r,@good_row L R C G H B V a n r.
Proof.
 destruct defaults as [[u t] [U T]].
 destruct (needed_dec n) as [[v [w [N [M P]]]]|Z].
 2: { exists (u,t). split;[split;auto|contradiction]. }
 destruct (positive_witness V v w (left_board O) M P) as [x [z [X [Z [I [J [Y _]]]]]]].
 assert (R0:through B V x n a) by (exists z,v,w;auto).
 pose proof (source_active Y I) as A.
 destruct (heads_operand x (left_board O) (left_good O) (common_good O) X)
   as [[T1 T2]|[T1 T2]].
 - destruct (label L x) as [b|l] eqn:E.
   + pose proof (keep_internal (left_board O) x T2 E);congruence.
   + exists (u,fun j=>if Nat.eq_dec j l then inl n else t j). split.
     * split;[exact U|]. intros j K. cbn [snd]. destruct Nat.eq_dec;[subst j|apply T;auto].
       exact (@var_force _ _ _ _ _ _ _ _ O F x l n T2 E A R0).
     * intro. right. exists l. split.
       -- apply (deleted_spec l (left_board O));exists x;auto.
       -- split;[exists x;auto|]. cbn [snd]. destruct Nat.eq_dec;congruence.
 - exists (fun j=>if Nat.eq_dec j x then inl n else u j,t). split.
   + split;[|exact T]. intros j K. cbn [fst]. destruct Nat.eq_dec;[subst j|apply U;auto].
     exact (@ctx_force _ _ _ _ _ _ _ _ O F x n T2 R0).
   + intro. left. apply in_flat_map in T1. destruct T1 as [q [Q I0]].
     exists q;split;auto. exists x;split;auto. cbn [fst];destruct Nat.eq_dec;congruence.
Qed.
Theorem choose_rows : exists r:nat->choose_pair,
 forall i,i<S (length a) -> @good_row L R C G H B V a i (r i).
Proof.
 destruct (@select_finite choose_pair ((fun _=>inl 0),(fun _=>inl 0))
  (seq 0 (S (length a))) (@good_row L R C G H B V a) (fun n _=>choose_row n)) as [r U].
 exists r. intros i I. apply U,in_seq;lia.
Qed.
End Choose.
