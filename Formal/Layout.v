From Coq Require Import List Arith.
Require Import Sharing Indexed Frames Draw.
Set Implicit Arguments.
Record layout := {
 replicas : list nat;
 level : nat->nat;
 origin : nat->nat;
 main : nat->nat->nat;
 ports : nat->list address;
 batches : list nat;
 layer : nat->nat;
 hole : nat->nat
}.
Definition connects (l:layout) j (a b:address) :=
 match a,b with
 | inl i,inl c=> In c (batches l) /\ layer l c=j /\ hole l c=i
 | inr z,inr u=> u=main l j z
 | _,_=>False end.
Record allocation (f:plan) (q:nat->nat) (l:layout) : Prop := {
 reps_unique : NoDup (replicas l);
 batch_unique : NoDup (batches l);
 rep_valid : forall y,In y (replicas l) ->
    level l y<count f /\ outside f (level l y) (origin l y);
 main_ok : forall j z,j<count f -> outside f j z ->
    In (main l j z) (replicas l) /\ level l (main l j z)=j /\ origin l (main l j z)=z;
 ports_ok : forall y,In y (replicas l) ->
    Forall2 (connects l (level l y)) (successors f (level l y) (origin l y)) (ports l y);
 batch_edge : forall c,In c (batches l) -> layer l c<count f /\
    exists z,outside f (layer l c) z /\ In (inl (hole l c)) (successors f (layer l c) z);
 batch_size : forall (dec:forall a b:address,{a=b}+{a<>b}) c,In c (batches l) ->
    count_occ dec (flat_map (ports l) (replicas l)) (inl c)=q (hole l c)
}.
Definition allocates :=
 forall f D q,sound_plan f D -> groups D q -> exists l, allocation f q l.
