(* The universal finite expansion. Each occurrence is named by its
   initial vertex and a reversed path of successor positions. *)
Require Export ColKids ColModel ColFactor.
Require Import ColRigidChoice.
Import ListNotations.
Set Implicit Arguments.
Definition addr_dec : forall a b:addr, {a=b}+{a<>b}.
Proof. decide equality;[apply list_eq_dec;exact Nat.eq_dec|apply Nat.eq_dec]. Defined.

Lemma assemble G H m (O:graph_ok G)
 (L:forall x,live G x->live H (cv m x))
 (V:forall x,internal G x->label H (cv m x)=label G x /\ args H (cv m x)=map (cv m) (args G x))
 (E:forall x i,valid G (Iedge x i)->ci m (Iedge x i)=Iedge (cv m x) i)
 (R:forall x i,valid G (Iroot x i)->valid H (ci m (Iroot x i)) /\ head H (ci m (Iroot x i))=cv m x):
 rigid G H m.
Proof.
 constructor;auto.
 - intros [x i|x i] U;[|exact (proj1 (R x i U))].
   rewrite (E _ _ U). split;[apply L;exact (proj1 U)|].
   rewrite (proj2 (V _ (edge_int O U))),length_map. exact (proj2 U).
 - intros [x i|x i] U;[|exact (proj2 (R x i U))].
   rewrite (E _ _ U). cbn [head]. rewrite (proj2 (V _ (edge_int O U))).
   rewrite (nth_indep _ _ (cv m 0)) by (rewrite length_map;exact (proj2 U)).
   apply map_nth.
Qed.
Definition names_exact Q c xs := forall a,In a xs <-> node Q c a.
Section Expansion.
Context {ar Q E c} (O:object ar Q) (C:classes ar Q E c)
 {xs:list addr} (D:NoDup xs) (X:names_exact Q c xs).
Definition enc a := ColRigidChoice.index addr_dec a xs.
Definition dec z:= nth z xs (old 0).
Definition entry x:=enc (old x).
Definition tint z:=cls Q c (dec z).
Definition expansion := Graph (seq 0 (length xs)) (fun z=>label Q (tint z))
 (fun z=>map enc (kids Q c (dec z)))
 (fun z=>match snd (dec z) with []=>roots Q (fst (dec z))|_=>0 end).
Let P:=expansion.
Lemma in_P z: live P z <-> z<length xs.
Proof. change (In z (seq 0 (length xs)) <-> z<length xs). rewrite in_seq;lia. Qed.
Lemma encode a (N:node Q c a) : live P (enc a) /\ dec (enc a)=a.
Proof.
 rewrite in_P. exact (ColRigidChoice.index_spec addr_dec a xs (old 0) (proj2 (X a) N)).
Qed.
Lemma decode z (Z:live P z): node Q c (dec z) /\ enc (dec z)=z.
Proof.
 apply in_P in Z. split;[apply X;apply nth_In;auto|exact (index_back addr_dec (old 0) D Z)].
Qed.
Lemma orig x (U:live Q x):live P (entry x) /\ dec (entry x)=old x.
Proof. exact (encode (base Q c x U)). Qed.
Lemma unpack z (Z:live P z) : exists a,node Q c a /\ z=enc a.
Proof. exists (dec z);destruct (decode _ Z);auto. Qed.
Lemma map_read (f:addr->nat) a (N:node Q c a) :
 map (fun z=>f (dec z)) (map enc (kids Q c a))=map f (kids Q c a).
Proof.
 rewrite map_map. apply map_ext_in. intros b I. rewrite (proj2 (encode (kids_live O N b I)));auto.
Qed.
Lemma paint : painted Q c P tint.
Proof.
 intros z Z. pose proof (proj1 (decode z Z)) as N.
 split;[exact (proj1 (color_valid O C N))|]. split;[reflexivity|].
 exact (eq_trans (map_read (cls Q c) N) (kids_color C N)).
Qed.
Lemma exp_ok : graph_ok P.
Proof.
 apply (painted_good O paint);[apply seq_NoDup|].
 intros u z U Z. apply in_map_iff in Z as [b [<- B]].
 exact (proj1 (encode (kids_live O (proj1 (decode u U)) _ B))).
Qed.
Definition insert : cmap := (entry,fun j=>match j with
 | Iedge x k=>Iedge (entry x) k | Iroot x k=>Iroot (entry x) k end).
Lemma ins_rigid : rigid Q P insert.
Proof.
 apply (@assemble Q P insert (proj1 O)).
 - intros x V;exact (proj1 (orig _ V)).
 - intros x U. change (label Q (cls Q c (dec (entry x)))=label Q x /\
    map enc (kids Q c (dec (entry x)))=map entry (args Q x)).
   rewrite (proj2 (orig _ (proj1 U))). split;[exact (proj1 (c_op C U))|].
   unfold kids,old;cbn [fst snd]. destruct (proj2 U) as [a L]. rewrite L,map_map;auto.
 - reflexivity.
 - intros x k [U I]. split;[split;[exact (proj1 (orig x U))|]|reflexivity].
   change (k<match snd (dec (entry x)) with []=>roots Q (fst (dec (entry x)))|_=>0 end).
   rewrite (proj2 (orig x U));exact I.
Qed.
Lemma root_origin z k (V:valid P (Iroot z k)):
 exists x,valid Q (Iroot x k) /\ entry x=z.
Proof.
 destruct V as [Z I]. destruct (decode _ Z) as [N T].
 change (k<match snd (dec z) with []=>roots Q (fst (dec z))|_=>0 end) in I.
 destruct (dec z) as [x [|j p]];cbn in I;[|lia].
 exists x. split;[split;[inversion N;subst;auto|auto]|exact T].
Qed.
Lemma into_child x p i (N:node Q c (x,p)) (B:opened Q (x,p))
 (I:i<length (args Q (cls Q c (x,p)))) :
 In (enc (x,i::p)) (args P (enc (x,p))).
Proof.
 change (In (enc (x,i::p)) (map enc (kids Q c (dec (enc (x,p)))))).
 rewrite (proj2 (encode N)). apply in_map;exact (has_son B I).
Qed.
Lemma exp_object : object ar P.
Proof.
 split;[apply exp_ok|]. split;[exact (painted_rank O paint)|].
 intros z Z. destruct (unpack z Z) as [a [N ->]]. destruct N as [x U|x p i N B I].
 - destruct (proj2 (proj2 O) _ U) as [L|[j [V K]]].
   + left. split;[exact (proj1 (orig _ U))|].
     change (exists a,label P (cv insert x)=inl a).
     rewrite (proj1 (ri ins_rigid L)). exact (proj2 L).
   + right. exists (ci insert j). split;[exact (rp ins_rigid _ V)|].
     rewrite (rh ins_rigid _ V),K;auto.
 - right. destruct (In_nth _ _ 0 (into_child N B I)) as [j [T H]].
   exists (Iedge (enc (x,p)) j). exact (conj (conj (proj1 (encode N)) T) H).
Qed.
Lemma exp_respects (V:equations Q E) : respects E P insert.
Proof.
 intros x y I. destruct (V _ _ I) as [U W].
 apply (color_bisim exp_ok paint (entry x) (entry y) (proj1 (orig _ U)) (proj1 (orig _ W))).
 unfold tint. rewrite (proj2 (orig _ U)),(proj2 (orig _ W));exact (c_eq C _ _ I).
Qed.
End Expansion.
