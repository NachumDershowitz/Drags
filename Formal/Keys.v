From Coq Require Import List Arith.
Require Import Sharing Indexed Interface Frames OccurrenceTrace OccurrencePresent BlockLoads BlockStage Joint.
Set Implicit Arguments.
Record keys C G B V (a b:pairs) (key:nat -> address) : Prop := {
 forwards : forall j v w,nth_error b j=Some (v,w) ->
  match key j with
  | inl n=>nth_error a n=Some (v,w) /\ keep B v=true /\ keep V w=true
  | inr z=>live C z /\ keep B z=true /\ keep V z=true /\ v=z /\ w=z
  end;
 unique_key : forall i j n,i<length b -> j<length b ->
    key i=inl n -> key j=inl n -> i=j;
 counted : forall n v w,nth_error a n=Some (v,w) -> keep B v=true ->
    (exists j,j<length b /\ key j=inl n) \/ 0<block_load C G B V v w
}.
