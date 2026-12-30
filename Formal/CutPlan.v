From Coq Require Import List Arith Lia Bool.
Require Import Sharing Indexed ChurchRosser Interface Frames Stack Layout Tests Protocol.
Import ListNotations.
Set Implicit Arguments.
Definition piece := (nat*bool)%type.
Definition side (b:bool) (l:list nat) : list piece := map (fun c=>(c,b)) l.
Definition forms (A:piece->named) (l:list piece) (P:named) :=
 (forall p,In p l -> provides (A p) P) /\
 (forall y, live P y -> exists p x,In p l /\ bisim (A p) P x y) /\
 (forall y, rooted P y -> exists p x,In p l /\ mates (A p) P x y).
Definition active D t c a := deleted t a=true /\ positive D a /\ destination t c a=None.
Definition slice D t (p:nat->nat->nat) c :=
 @Build_plan 1 (Nat.lt_0_succ 0) (deleted t)
 (fun _ a=>active D t c a) (fun _ a=>inr (p c a)) (fun _ _=>[])
 (fun _ a=>match destination t c a with Some i=>inl i|None=>inr a end)
 (fun n=>if Nat.eq_dec n c then option_map (fun w=>(inl (fst w),snd w)) (reserve t c) else None).
Definition exact_mask D t p U (m:nat->bool) :=
 forall v,m v=true <-> exists c a,In c U /\ active D t c a /\ v=p c a.
Definition base := old.
Definition res n:=new (old n).
Definition grp c:=new (new c).
Inductive member (f:plan) (l:layout) : nat->Prop :=
 | mbase j : j<count f -> member f l (base j)
 | mres n i k : register f n=Some (inl i,k) -> member f l (res n)
 | mgrp c : In c (batches l) -> member f l (grp c).
Definition idx l c := match unpack c with inl j=>j | inr u=>
 match unpack u with inl _=>0|inr v=>layer l v end end.
Definition rsv f (q:nat->nat) l c : option (nat*nat) :=
 match unpack c with inl _=>None | inr u=>
 match unpack u with
 | inl n=>match register f n with Some (inl i,k)=>Some (i,k)|_=>None end
 | inr v=>Some (hole l v,q (hole l v)) end end.
Definition dest f l c a := match redirect f (idx l c) a with
 | inl i=>Some i|inr _=>None end.
Record specifies f q l t : Prop := {
 members:forall c,In c (universe (sample t)) <-> member f l c;
 deletion:deleted t=remove_label f;
 reserves:reserve t=rsv f q l;
 dests:destination t=dest f l
}.
Definition port (a:address) : address :=
 match a with inl c=>inl (grp c)|inr y=>inr y end.
Definition put l n (a:address) : address :=
 match a with inl _=>inl (res n)|inr z=>inr (main l 0 z) end.
Definition bind f l (d:nat->nat*nat) v :=
 let '(c,a):=d v in
 match redirect f (idx l c) a with inr z=>inr (main l (idx l c) z)|inl i=>inl i end.
Definition restore f l m d :=
 @Build_plan 1 (Nat.lt_0_succ 0) m
 (fun _ y=>In y (replicas l))
 (fun _ y=>mark f (level l y) (origin l y))
 (fun _ y=>map port (ports l y))
 (fun _=>bind f l d)
 (fun n=>option_map (fun w=>(put l n (fst w),snd w)) (register f n)).
Lemma on_base l j : idx l (base j)=j.
Proof. unfold idx,base;now rewrite even_l. Qed.
Lemma on_res l n : idx l (res n)=0.
Proof. unfold idx,res;now rewrite odd_r,even_l. Qed.
Lemma on_grp l c : idx l (grp c)=layer l c.
Proof. unfold idx,grp;now rewrite !odd_r. Qed.
Lemma save_base f q l j : rsv f q l (base j)=None.
Proof. unfold rsv,base;now rewrite even_l. Qed.
Lemma save_res f q l n i k : register f n=Some (inl i,k) -> rsv f q l (res n)=Some (i,k).
Proof. unfold rsv,res;intros H;now rewrite odd_r,even_l,H. Qed.
Lemma save_grp f q l c : rsv f q l (grp c)=Some (hole l c,q (hole l c)).
Proof. unfold rsv,grp;now rewrite !odd_r. Qed.
Lemma idx_ok f q l (L:allocation f q l) c : member f l c -> idx l c<count f.
Proof.
 destruct 1;[now rewrite on_base|rewrite on_res;apply nonempty|].
 rewrite on_grp. exact (proj1 (batch_edge L _ H)).
Qed.
