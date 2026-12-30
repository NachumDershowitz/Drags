(* The labels on outside vertices are pulled back along back. This
   permits extra copies of a context vertex with several surviving roots. *)
From Coq Require Import List Arith.
Require Import Sharing Indexed Interface Frames Draw Single Stack OccurrencePairing OccurrencePresent.
Set Implicit Arguments.
Definition owns_at (xs:list nat) (back:nat->nat) (a:address) (u:nat) :=
 match a with inl n => nth_error xs n=Some u | inr z=>back z=u end.
Definition landing G B xs back a x :=
 exists u, owns_at xs back a u /\
    bisim (output G B) (output G B) (resolve G B x) u.
Record trace (D C G:graph) (B:board) (xs:list nat) (P:named)
 (f:plan) (back:nat->nat) (next:nat->nat->address) : Prop := {
 deletion : forall x, live D x -> retained f (label D x)=keep B x;
 outside_ok : forall i z,i<count f -> outside f i z ->
      live C (back z) /\ keep B (back z)=true /\
      mark f i z=label C (back z) /\ successors f i z=map (next i) (args C (back z));
 outside_all : forall i x,i<count f -> live C x -> keep B x=true ->
      exists z, outside f i z /\ back z=x;
 incoming_route : forall i x a, i<count f -> live D x -> label D x=inr a ->
      remove_label f a=true -> landing G B xs back (redirect f i a) x;
 context_route : forall i x,i<count f -> live C x -> landing G B xs back (next i x) x;
 covers_output : equal_values P (output G B);
 register_out : forall y,rooted P y -> exists a u,
     register f (name P y)=Some (a,roots P y) /\ owns_at xs back a u /\
     bisim P (output G B) y u;
 register_in : forall n a k,register f n=Some (a,k) ->
     exists y,rooted P y /\ name P y=n /\ roots P y=k
}.
