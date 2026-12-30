(* A single list of ordered pairs and two equally long ordered lists
   of owners encode the same occurrence matching. *)
From Coq Require Import List Arith Lia Permutation.
Require Import Sharing Sums Indexed BlockLoads BlockStage OccurrencePairing
 OccurrenceProduct.
Set Implicit Arguments.

Lemma ordered_numbering D xs (d:graph_ok D) (O:order_of D xs) : numbering D xs.
Proof.
 intro x. unfold val. destruct (has D x) eqn:H.
 - apply has_iff in H. exact (root_count O d x H).
 - apply count_occ_not_In. intro X.
   pose proof (root_live O x X) as K. apply has_iff in K;congruence.
Qed.
Lemma numbering_order D xs (d:graph_ok D) : numbering D xs <-> order_of D xs.
Proof.
 split;[|apply ordered_numbering;auto]. intro H.
 apply (proj2 (Permutation_count_occ Nat.eq_dec _ _)). intro x.
 rewrite H. exact (@ordered_numbering D (owners D) d (Permutation_refl _) x).
Qed.
Theorem pair_orders D E a (d:graph_ok D) (e:graph_ok E) :
 positions D E a <-> pairing D E (map fst a) (map snd a).
Proof.
 unfold positions,pairing.
 rewrite (numbering_order _ d),(numbering_order _ e),!length_map. tauto.
Qed.

Lemma paired_block a x y :
 paired_at (map fst a) (map snd a) x y <-> 0<mult a x y.
Proof.
 unfold mult. change (paired_at (map fst a) (map snd a) x y <-> count_occ pair_eq a (x,y)>0). rewrite <-count_occ_In. split.
 - intros [n [X Y]]. rewrite nth_error_map in X,Y.
   destruct (nth_error a n) as [[u v]|] eqn:H;[|discriminate].
   simpl in X,Y. inversion X;inversion Y;subst. eapply nth_error_In;eauto.
 - intro H. apply In_nth_error in H. destruct H as [n H]. exists n.
   now rewrite !nth_error_map,H.
Qed.
Theorem operation_corresponds D E C G H W V a (A:BlockStage.operation D E C G H W V a) :
 corresponding D E C (map fst a) (map snd a) W V.
Proof.
 split;[exact (choices A)|]. intros x X. pose proof (routing A x X) as T.
 destruct (W x),(V x);try exact T. apply paired_block;exact T.
Qed.
Theorem residual_retains C G H W V a b (J:BlockStage.residual C G H W V a b) :
 OccurrenceProduct.retained C (map fst a) (map snd a) (map fst b) (map snd b).
Proof.
 intros x y P. rewrite paired_block. apply (trace_back J). now apply paired_block.
Qed.
Theorem indexed_physical_product D E C G H W V a b
 (A:BlockStage.operation D E C G H W V a)
 (J:BlockStage.residual C G H W V a b)
 (F:indexed_sharing D E (map fst a) (map snd a)) :
 indexed_sharing (output G W) (output H V) (map fst b) (map snd b).
Proof.
 refine (common_context (left_good A) (right_good A) (common_good A)
  F (left_board A) (right_board A) (operation_corresponds A) _ (residual_retains J)).
 apply pair_orders;[| |exact (identified J)].
 - exact (output_ok (proj1 (proj2 (left_board A))) (proj1 (proj2 (proj2 (left_board A))))).
 - exact (output_ok (proj1 (proj2 (right_board A))) (proj1 (proj2 (proj2 (right_board A))))).
Qed.
