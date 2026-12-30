From Coq Require Import List Arith Bool Lia Permutation.
Require Import Wiring Sharing Indexed Interface RootMaps Sums Product FiniteStages
 OccurrencePairing BlockLoads BlockStage BlockCounts OrderBridge.
Set Implicit Arguments.

Require Import BlockLegacy.
Lemma whole_bound D E a x (A:whole D E a) (X:rooted D x) : exists y,mates D E x y.
Proof.
 assert (T:In x (map fst a)).
 { apply (proj2 (count_occ_In Nat.eq_dec _ _)). rewrite (proj1 (proj1 A)).
   unfold val. rewrite (proj2 (has_iff D _) (proj1 X));exact (proj2 X). }
 apply in_map_iff in T. destruct T as [[v w] [H U]]. simpl in H;subst.
 exists w;apply (proj2 A);apply positive_pair;auto.
Qed.
Lemma whole_aligned D E a (A:whole D E a) : aligned D E.
Proof.
 split;[intros x X;exact (whole_bound A X)|].
 intros y Y. destruct (whole_bound (reverse_whole A) Y) as [x M];exists x;apply mate_rev;auto.
Qed.
Theorem whole_converse (D E P Q:named) C G H B V a b
 (P0:graph_of P=output G B) (Q0:graph_of Q=output H V)
 (A:whole D E a) (F:whole P Q b)
 (O:operation D E C G H B V a) (N:BlockStage.residual C G H B V a b) :
 extension D E P Q C G H B V (RootMaps.transport D E).
Proof.
 pose proof (whole_aligned A) as M. constructor.
 - exact (common_good O).
 - exact (left_board O).
 - exact (right_board O).
 - exact M.
 - intros;apply per_root;auto.
 - split;[exact (choices O)|]. intros z Z. pose proof (routing O z Z) as W.
   destruct (B z),(V z);try contradiction;auto.
   apply (proj2 A) in W. cbn [option_map]. rewrite <- (mate_unique W (per_root M (proj1 W)));auto.
 - exact P0.
 - exact Q0.
 - exact (whole_aligned F).
 - intros x y T. apply (proj2 F) in T. rewrite <- (proj2 A). exact (@trace_back _ _ _ _ _ _ _ N _ _ T).
Qed.

