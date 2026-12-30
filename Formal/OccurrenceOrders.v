(* The finite search space for an unspecified root bijection.  Owner
   lists can have repetitions.  Repeated trials need not be removed. *)
From Coq Require Import List Arith Lia Permutation.
Require Import Sharing OccurrencePairing.
Import ListNotations.
Set Implicit Arguments.

Fixpoint insert_root (x:nat) (l:list nat) : list (list nat) :=
 match l with
 | [] => [[x]]
 | y::k => (x::y::k)::map (cons y) (insert_root x k)
 end.
Fixpoint orders (xs:list nat) : list (list nat) :=
 match xs with
 | [] => [[]]
 | x::l => flat_map (insert_root x) (orders l)
 end.
Lemma insert_sound x l m : In m (insert_root x l) -> Permutation (x::l) m.
Proof.
 revert m. induction l as [|y l IH];intros m M.
 - destruct M as [<-|[]]. reflexivity.
 - destruct M as [<-|K];[reflexivity|].
   apply in_map_iff in K. destruct K as [r [<- J]].
   eapply Permutation_trans;[apply perm_swap|apply perm_skip,IH;auto].
Qed.
Lemma insert_complete x l k : In (l++x::k) (insert_root x (l++k)).
Proof.
 induction l as [|y l IH].
 - destruct k;now left.
 - right. cbn [app]. apply in_map. exact IH.
Qed.
Theorem orders_spec xs ys : In ys (orders xs) <-> Permutation xs ys.
Proof.
 revert ys. induction xs as [|x xs IH];intros ys.
 - split;[intros [<-|[]];constructor|intro H;apply Permutation_nil in H;subst;now left].
 - cbn [orders]. rewrite in_flat_map. split.
   + intros [l [T K]]. apply IH in T.
     eapply Permutation_trans;[apply perm_skip;exact T|apply insert_sound;exact K].
   + intro H. assert (I:In x ys) by (eapply Permutation_in;[exact H|now left]).
     apply in_split in I. destruct I as [l [k ->]]. exists (l++k). split.
     * apply IH. apply (Permutation_cons_inv (a:=x)).
       eapply Permutation_trans;[exact H|symmetry;apply Permutation_middle].
     * apply insert_complete.
Qed.

Definition order_dec (D:graph) xs : {order_of D xs}+{~order_of D xs}.
Proof.
 destruct (in_dec (list_eq_dec Nat.eq_dec) xs (orders (owners D))) as [Y|N].
 - left; apply orders_spec;auto.
 - right. intro T. apply N. now apply orders_spec.
Defined.
