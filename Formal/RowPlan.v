From Coq Require Import List Arith Bool.
Require Import Sharing Indexed Interface Frames Stack Rows Joint Keys.
Set Implicit Arguments.
Definition route_to (p:nat->address) i := lift1 (p i).
Definition bank (key:nat->address) n :=
 match key n with inl i=>inl i|inr _=>inr (new n) end.
Definition back (key:nat->address) z :=
 match unpack z with
 | inl u=>u
 | inr n=>match key n with inl _=>0 | inr u=>u end
 end.
Definition occupants C B (b:pairs) (key:nat->address) :=
 map old (filter (keep B) (verts C)) ++
 map new (filter (fun n=>match key n with inl _=>false|inr _=>true end) (seq 0 (length b))).
Definition ledger (b:pairs) key n :=
 if n <? length b then Some (bank key n,1) else None.
Definition entry (r:nat->choose_pair) i := route_to (fst (r i)).
Definition makeplan L C B (a b:pairs) key (r:nat->choose_pair) :=
 @Build_plan (S (length a)) (Nat.lt_0_succ _) (deleted L B)
 (fun _ z=>In z (occupants C B b key))
 (fun _ z=>label C (back key z))
 (fun i z=>map (entry r i) (args C (back key z)))
 (fun i=>route_to (snd (r i))) (ledger b key).
