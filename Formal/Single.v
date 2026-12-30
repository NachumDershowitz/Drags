(* A particular member of a frame list with the same root register. *)
From Coq Require Import Arith.
Require Import Frames.
Definition single (f:plan) (i:nat) : plan :=
 @Build_plan 1 (Nat.lt_0_succ 0) (remove_label f) (fun _=>outside f i)
 (fun _=>mark f i) (fun _=>successors f i) (fun _=>redirect f i) (register f).
