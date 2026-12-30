From Coq Require Import List Arith.
Require Import Sharing Indexed Interface Frames OccurrenceTrace OccurrencePresent BlockLoads BlockStage.
Set Implicit Arguments.
Definition target (a:pairs) C B V (t:address) :=
 match t with
 | inl n=>exists v w,nth_error a n=Some (v,w) /\ keep B v=true /\ keep V w=true
 | inr z=>live C z /\ keep B z=true /\ keep V z=true
 end.
Definition ctx_ok_at a C G H B V z t :=
 target a C B V t /\
 landing G B (map fst a) (fun x=>x) t z /\
 landing H V (map snd a) (fun x=>x) t z.
Definition by_label D G B xs l t :=
 forall x,live D x -> label D x=inr l ->
 landing G B xs (fun u=>u) t x.
Definition input_ok_at L R a C G H B V l t :=
 target a C B V t /\
 by_label L G B (map fst a) l t /\ by_label R H V (map snd a) l t.
Definition bound L B l :=
 exists x, live L x /\ label L x=inr l /\ keep B x=false.
Definition through B V x n (a:pairs) :=
 exists z v w,Wiring.ge B x z /\ B z=Some v /\ V z=Some w /\
            nth_error a n=Some (v,w) /\ keep B v=true.
