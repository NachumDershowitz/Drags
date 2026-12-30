(* The enriched left match fixes a target for every context sprout.
   This corollary uses the actual block capacities and coherent boards.
   Different bindings into the common context are allowed on the right. *)
From Coq Require Import List Arith Permutation.
Require Import Sharing Indexed OccurrencePairing OccurrenceProduct OccurrenceUnique
 BlockStage OrderBridge.
Set Implicit Arguments.

Lemma binding_common L R C G H B W a
 (U:BlockStage.operation L R C G H B W a) :
 compatible_copy_occ L R C C B W (fun x=>x) (map fst a) (map snd a).
Proof.
 split;[split|exact (proj2 (operation_corresponds U))].
 - split;[rewrite map_id;reflexivity|]. intros x X. rewrite map_id;auto.
 - intros s x t S X M N. pose proof (choices U s x S X M N) as P.
   destruct (B s) as [y|], (W x) as [v|];try exact P.
   split;[exact (proj1 (bisim_step P))|exact P].
Qed.

Theorem physical_uniqueness ar L R C G H K B W V a
 (A:BlockStage.operation L R C G H B W a)
 (A':BlockStage.operation L R C G K B V a)
 (nv:no_new_variables L R)
 (route:forall z,live C z -> W z=V z)
 (h:Wiring.Good ar H) (k:Wiring.Good ar K) :
 sharing (output H W) (output K V).
Proof.
 destruct (right_board A) as [S [_ [T [F _]]]].
 destruct (right_board A') as [S' [_ [T' [F' _]]]].
 pose proof (proj1 (pair_orders a (left_good A) (right_good A)) (pos A)) as J.
 exact (@theorem84_occurrences ar L R C C C H K (fun x=>x) (fun x=>x)
   (map fst a) (map snd a) B W V V
   (right_good A) (common_good A) (common_good A) (common_good A)
   h k S S' nv J (binding_common A) (binding_common A')
   route (fun _ _=>eq_refl) T T' F F').
Qed.

Theorem physical_bisimilar_splits ar L R C G H K B W V a
 (A:BlockStage.operation L R C G H B W a)
 (A':BlockStage.operation L R C G K B V a)
 (nv:no_new_variables L R)
 (split_values:forall x y z,0<mult a x y -> 0<mult a x z -> bisim R R y z)
 (h:Wiring.Good ar H) (k:Wiring.Good ar K) :
 sharing (output H W) (output K V).
Proof.
 destruct (right_board A) as [S [_ [T [F _]]]].
 destruct (right_board A') as [S' [_ [T' [F' _]]]].
 assert (J:functional_values R (map fst a) (map snd a)).
 { intros x y z Y Z. apply (split_values x);now apply paired_block. }
 exact (@theorem84_bisimilar_splits ar L R C C C H K (fun x=>x) (fun x=>x)
   (map fst a) (map snd a) B W V
   (right_good A) (common_good A) (common_good A) (common_good A)
   h k S S' nv J (binding_common A) (binding_common A') T T' F F').
Qed.
