(* One residual occurrence per register entry. Inside names are
   injective because the chosen keys are. A distinct outside copy
   is used for each outside occurrence, even at the same vertex. *)
From Coq Require Import List Arith Lia.
Require Import Sharing Frames Stack Keys RowPlan.
Set Implicit Arguments.

Lemma ledger_at b key n u k :
 ledger b key n=Some (u,k) <-> n<length b /\ u=bank key n /\ k=1.
Proof.
 unfold ledger. destruct (Nat.ltb_spec n (length b)).
 - split;[intro E;inversion E;auto|intros [_ [-> ->]];auto].
 - split;[discriminate|intros [F _];lia].
Qed.

Section Book.
Context {C G:graph} {B V:board} {a b:pairs} {key:nat->address}.
Variable K:keys C G B V a b key.
Lemma ledger_inj n m u k j :
 ledger b key n=Some (u,k) -> ledger b key m=Some (u,j) -> n=m.
Proof.
 intros X Y. apply ledger_at in X as [P [T _]],Y as [Q [U _]].
 unfold bank in T,U. destruct (key n) as [i|x] eqn:I,(key m) as [l|y] eqn:J;
  try congruence.
 - assert (l=i) by congruence. subst l. exact (unique_key K P Q I J).
 - assert (new n=new m) by congruence. unfold new in *. lia.
Qed.

Lemma ledger_external n z k :
 ledger b key n=Some (inr z,k) -> In z (occupants C B b key).
Proof.
 intro X. apply ledger_at in X as [P [T _]].
 unfold bank in T. destruct (key n) as [i|x] eqn:I;[discriminate|].
 inversion T;subst. apply in_or_app. right. apply in_map,filter_In.
 split;[apply in_seq;lia|now rewrite I].
Qed.

End Book.
