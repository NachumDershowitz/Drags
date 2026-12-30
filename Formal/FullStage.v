(* Preservation of full pattern binding under physical restaging.
   The pointwise statement also covers an outer board that binds
   only the surviving, previously free pattern sprouts. *)
From Coq Require Import List Arith Bool.
Require Import Wiring Sharing Sums Product CoherentStages ContextStage Indexed Interface
 FiniteStages StageSide Monotonicity BlockLoads BlockStage FullBalance.
Set Implicit Arguments.

Lemma stage_domain L C K B W Z H X T U
 (S:staged L C K B W Z H X T U) x (P:live L x) :
 U x=None <-> B x=None /\ W x=None.
Proof.
 rewrite (stage_bind S x P). unfold join.
 destruct (B x),(W x);simpl;intuition congruence.
Qed.

(* Any restaging with the same final data has this domain, even
   when the intermediate context and the new wires are existential. *)
Lemma restaged_domain L C K F G J T B W U
 (I:board_ok L C G B) (O:board_ok (output G B) K J W)
 (A:board_ok L F T U) (E:same_data (output J W) (output T U))
 (sep:forall x,live G x -> ~live K x) x (P:live L x) :
 U x=None <-> B x=None /\ W x=None.
Proof.
 split.
 - intro N. pose proof (proj2 (proj1 E x) (proj1 (after_wiring x A P N))) as X.
   apply wire_live in X. destruct X as [X M]. split;[|exact M].
   destruct (part_cases (proj1 O) x X) as [D|Kx].
   + now apply wire_live in D; destruct D.
   + contradiction (sep x (proj1 (part_left (proj1 I) x P)) Kx).
 - intros [N M]. pose proof (proj1 (after_wiring x I P N)) as X.
   pose proof (proj1 (proj1 E x) (proj1 (after_wiring x O X M))) as Y.
   apply wire_live in Y. exact (proj2 Y).
Qed.

Lemma restaged_total L C K F G J T B W U
 (I:board_ok L C G B) (O:board_ok (output G B) K J W)
 (A:board_ok L F T U) (E:same_data (output J W) (output T U))
 (sep:forall x,live G x -> ~live K x)
 (bound:all_bound L B \/ all_bound (output G B) W) :
 all_bound L U.
Proof.
 intros x l P Q N. destruct (proj1 (restaged_domain I O A E sep x P) N) as [D M].
 destruct bound as [first|second].
 - exact (first x l P Q D).
 - destruct (after_wiring x I P D) as [X H].
   exact (second x l X (eq_trans H Q) M).
Qed.

Theorem lemma90_total L R C K G G' J J' B V W Y a b
 (inner:operation L R C G G' B V a)
 (N:residual C G G' B V a b)
 (outer:operation (output G B) (output G' V) K J J' W Y b)
 (M:modes (output G B) (output G' V) C K B W Y)
 (sep:forall x,live G x -> ~live K x)
 (sep':forall x,live G' x -> ~live K x)
 (fr:fresh_for G B K) (fr':fresh_for G' V K)
 (TL:all_bound L B) (TR:all_bound R V) :
 exists F T T' U U',
 operation L R F T T' U U' a /\ all_bound L U /\ all_bound R U' /\
 same_data (output J W) (output T U) /\ same_data (output J' Y) (output T' U') /\
 (uniform_pair L R B V -> uniform_pair (output G B) (output G' V) W Y ->
    uniform_pair L R U U') /\
 (forall p, residual K J J' W Y b p -> residual F T T' U U' a p).
Proof.
 destruct (lemma87_occurrences inner N outer M sep sep' fr fr')
    as [F [T [T' [U [U' [O [E [E' Q]]]]]]]].
 exists F,T,T',U,U'. split;[exact O|]. split.
 - exact (restaged_total (left_board inner) (left_board outer)
            (left_board O) E sep (or_introl TL)).
 - split.
   + exact (restaged_total (right_board inner) (right_board outer)
              (right_board O) E' sep' (or_introl TR)).
   + exact (conj E (conj E' Q)).
Qed.
