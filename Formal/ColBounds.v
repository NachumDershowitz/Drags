(* Worst-case expansion, with repeated argument positions counted. *)
Require Import ColBase ColAddr ColPaths ColValues.
Import ListNotations.
Set Implicit Arguments.

Definition active Q (c:nat->nat) x :=
 match label Q x,args Q (c x) with inr _,_::_=>true | _,_=>false end.
Definition count Q c := length (filter (active Q c) (verts Q)).
Fixpoint geometric d k := match k with 0=>0 | S i=>d*(1+geometric d i) end.

Lemma sum_bound {X:Type} (l:list X) (f:X->nat) n
 (M:forall x,In x l->f x<=n) : total l f<=length l*n.
Proof.
 unfold total;induction l as [|x xs IH];cbn;[lia|].
 specialize (IH (fun y I=>M y (or_intror I))). specialize (M _ (or_introl eq_refl));lia.
Qed.
Lemma tree_bound G d (g:graph_ok G) (D:forall x,live G x->length (args G x)<=d)
 n x (X:live G x) : descendants G n x<=geometric d n.
Proof.
 revert x X;induction n as [|n IH];intros x X;[reflexivity|].
 cbn [descendants geometric]. eapply Nat.le_trans;[|apply Nat.mul_le_mono_r;exact (D _ X)].
 apply sum_bound;intros y Y. apply Nat.add_le_mono_l. apply IH;exact (closed_args g x y X Y).
Qed.
Lemma total_active Q c n xs :
 total xs (spare Q c n) = total (filter (active Q c) xs) (spare Q c n).
Proof.
 unfold total;induction xs as [|x xs IH];[reflexivity|].
 cbn [filter fold_right]. rewrite IH. destruct (active Q c x) eqn:T;[auto|].
 assert (Z:spare Q c n x=0).
 { unfold spare,active in *. destruct (label Q x);[reflexivity|].
   destruct (args Q (c x)) eqn:E;[|discriminate]. destruct n;[reflexivity|].
   cbn [descendants]. change (total (map c (args Q (c x))) (fun y=>1+descendants (Tgraph Q c) n y)=0). rewrite E;reflexivity. }
 rewrite Z;auto.
Qed.

Section Bounds.
Context {ar Q E c n} (O:object ar Q) (C:classes ar Q E c) (S0:stop Q c n).
Let G:=Tgraph Q c.
Let m:=length (verts G).
Let o:=count Q c.
Let N:=length (verts Q).
Lemma fewer_classes : m+o<=N.
Proof.
 unfold m,o,N,count. rewrite <- length_app. apply NoDup_incl_length.
 - apply NoDup_app;[apply (once (Tgraph_ok O C))|apply NoDup_filter,once;exact (proj1 O)|].
   intros x X Y. apply (class_vertex C) in X as [V I]. apply filter_In in Y as [_ T].
   unfold active in T;rewrite I in T.
   destruct (label Q x) eqn:L;[discriminate|]. rewrite (leaf (proj1 O) x V L) in T;discriminate.
 - apply incl_app.
   + intros x X;exact (proj1 (proj1 (class_vertex C x) X)).
   + intros x X;apply filter_In in X;tauto.
Qed.

Lemma economical_depth : incl (places Q c n) (places Q c (m-1)).
Proof.
 intros [x p] F. apply (places_spec O C S0) in F.
 destruct (indexed_address F) as [X K]. unfold places;apply in_flat_map.
 exists x;split;[exact X|].
 eapply subtree_mono;[exact K|]. cbn [snd].
 destruct (node_origin F) as [Z|[a Z]];cbn in Z;[rewrite Z;cbn;lia|].
 destruct (lt_dec (length p) m);[lia|].
 pose proof (long_walk_cycle (Tgraph_ok O C) (node_walk O C F) (proj1 (Nat.nlt_ge _ _) n0)) as T.
 destruct (every_length T n) as [y Y]. contradiction (@S0 x a X Z y Y).
Qed.

Variable d:nat.
Hypothesis D:forall x,live Q x -> length (args Q x)<=d.

Theorem expansion_bound :
 length (places Q c n) <= N+o*geometric d (N-o-1).
Proof.
 assert (I:incl (places Q c n) (places Q c (N-o-1))).
 { eapply incl_tran;[apply economical_depth|].
   intros a F;unfold places in *;apply in_flat_map in F as [x [X K]].
   apply in_flat_map. exists x;split;[exact X|].
   eapply subtree_mono;[exact K|pose proof fewer_classes;lia]. }
 pose proof (NoDup_incl_length (places_once c n (proj1 O)) I) as B.
 rewrite (places_size Q c (N-o-1)) in B.
 eapply Nat.le_trans;[exact B|]. apply Nat.add_le_mono_l. rewrite total_active.
 apply sum_bound. intros x X. apply filter_In in X as [V _].
 unfold spare;destruct (label Q x);[lia|].
 apply tree_bound;[exact (Tgraph_ok O C)| |].
 - intros y Y. change (length (map c (args Q y))<=d). rewrite length_map.
   apply D;exact (proj1 (proj1 (class_vertex C y) Y)).
 - apply (class_vertex C);exact (conj (c_live C x V) (c_id C x V)).
Qed.
End Bounds.


Lemma geom_unary k : geometric 1 k=k.
Proof. induction k;cbn;lia. Qed.
Lemma unary_max N o :
 o*geometric 1 (N-o-1) <= ((N-1)*(N-1))/4.
Proof.
 rewrite geom_unary. apply Nat.div_le_lower_bound;[lia|].
 destruct (le_dec o (N-1)).
 - replace (N-1) with (o+(N-o-1)) by lia. generalize (N-o-1);intro k. destruct (le_dec k o);[replace o with (k+(o-k)) by lia|replace k with (o+(k-o)) by lia];nia.
 - replace (N-o-1) with 0 by lia;nia.
Qed.
Lemma geom_growth d (D:2<=d) k a :
 S a*geometric d k<=geometric d (a+k).
Proof.
 induction a as [|a IH].
 - cbn;lia.
 - rewrite Nat.add_succ_l.
   change (S (S a)*geometric d k <= d*(1+geometric d (a+k))).
   assert (U:geometric d k<=geometric d (a+k)) by nia. nia.
Qed.
Lemma branching_max N o d (D:2<=d) :
 o*geometric d (N-o-1) <= geometric d (N-2).
Proof.
 destruct o as [|a];[cbn;lia|].
 destruct (le_dec (a+2) N).
 - eapply Nat.le_trans;[apply geom_growth;exact D|].
   replace (a+(N-S a-1)) with (N-2) by lia;reflexivity.
 - replace (N-S a-1) with 0 by lia. cbn;lia.
Qed.

Section Final.
Context {ar Q E c n} (O:object ar Q) (C:classes ar Q E c) (S0:stop Q c n).
Let N:=length (verts Q).
Theorem nullary_size (D:forall x,live Q x -> length (args Q x)<=0) :
 length (places Q c n)=N.
Proof.
 pose proof (expansion_bound O C S0 D) as B.
 assert (M:forall k,geometric 0 k=0) by (intros [|k];auto).
 rewrite M in B. rewrite places_size in B|-*. unfold N;lia.
Qed.
Theorem unary_size (D:forall x,live Q x -> length (args Q x)<=1) :
 length (places Q c n)<=N+((N-1)*(N-1))/4.
Proof.
 eapply Nat.le_trans;[exact (expansion_bound O C S0 D)|].
 apply Nat.add_le_mono_l,unary_max.
Qed.
Theorem branching_size d (B:2<=d) (D:forall x,live Q x -> length (args Q x)<=d) :
 length (places Q c n)<=N+geometric d (N-2).
Proof.
 eapply Nat.le_trans;[exact (expansion_bound O C S0 D)|].
 apply Nat.add_le_mono_l,branching_max;exact B.
Qed.
End Final.

