(* Finite comparisons with two isolated constants. *)
From Coq Require Import List Arith Permutation.
Require Import Sharing Indexed RootMaps ExplicitMaps DecideIndexed.
Import ListNotations.

Definition constants (f m:nat->nat) : named.
Proof.
 refine (@Named (Graph [0;1] (fun x=>inl (f x)) (fun _=>[]) m)
                (fun x=>x) _ _).
 - constructor.
   + change (NoDup [0;1]). repeat constructor; simpl; intuition discriminate.
   + intros x y _ H. inversion H.
   + reflexivity.
 - auto.
Defined.

Definition pair := constants (fun x=>x) (fun _=>1).
Definition swap x := 1-x.
Lemma swap_valid : fibre_map pair pair swap.
Proof.
 split.
 - change (Permutation [1;0] [0;1]). apply perm_swap.
 - reflexivity.
Qed.

Lemma same_graph_identity :
 indexedb pair (carry pair pair (forget_names (root_identity pair))) = true.
Proof. reflexivity. Qed.

Lemma same_graph_swapped :
 indexedb pair (carry pair pair swap_valid) = false.
Proof. reflexivity. Qed.

Lemma only_multiplicity_differs :
 indexedb pair (constants (fun x=>x) (fun _=>2)) = false.
Proof. reflexivity. Qed.

(* The name, value and weight at the one rooted vertex agree. A second
   value that appears only in the rootless component still matters. *)
Definition first_only x := 1-x.
Lemma hidden_value_differs :
 indexedb (constants (fun x=>x) first_only)
          (constants (fun _=>0) first_only) = false.
Proof. reflexivity. Qed.

(* Equal values are allowed to repeat, including under distinct names. *)
Definition twins := constants (fun _=>0) (fun _=>1).
Lemma twins_swap_valid : fibre_map twins twins swap.
Proof.
 split.
 - change (Permutation [1;0] [0;1]). apply perm_swap.
 - reflexivity.
Qed.
Lemma equal_values_swapped :
 indexedb twins (carry twins twins twins_swap_valid) = true.
Proof. reflexivity. Qed.
