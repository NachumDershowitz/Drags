Require Import ColBase.
Import ListNotations.
Set Implicit Arguments.
Definition addr := (nat*list nat)%type.
Fixpoint trace (G:graph) (x:nat) (l:list nat) :=
 match l with []=>x | i::p=>nth i (args G (trace G x p)) 0 end.
Definition cls Q c (a:addr) := trace (Tgraph Q c) (c (fst a)) (snd a).
Definition opened Q (a:addr):Prop := snd a<>[] \/ exists b,label Q (fst a)=inr b.
Inductive node Q c : addr->Prop :=
| base x:live Q x->node Q c (x,[])
| grow x p i:node Q c (x,p)->opened Q (x,p)->
     i<length(args Q (cls Q c (x,p)))-> node Q c (x,i::p).

