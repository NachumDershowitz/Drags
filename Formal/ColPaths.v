(* Addresses in the freely expanded graph. Paths are written with the
   newest slot first. A repeated argument still creates a new address. *)
Require Import ColBase ColAddr.
Import ListNotations.
Set Implicit Arguments.

Definition openb Q (a:addr) :=
 match snd a with
 | []=>match label Q (fst a) with inr _=>true | _=>false end
 | _::_=>true
 end.
Lemma openb_spec Q a : openb Q a=true <-> opened Q a.
Proof.
 unfold openb,opened. destruct (snd a);[destruct (label Q (fst a))|].
 - split;[discriminate|intros [F|[b F]];congruence].
 - split;[intros;right;eexists;reflexivity|auto].
 - split;[left;discriminate|auto].
Qed.
Definition indices Q c a :=
 if openb Q a then seq 0 (length (args Q (cls Q c a))) else [].
Lemma index_spec Q c a i : In i (indices Q c a) <->
 opened Q a /\ i<length (args Q (cls Q c a)).
Proof.
 unfold indices. rewrite <- openb_spec.
 destruct (openb Q a);[rewrite in_seq;lia|split;[intros []|intros [D _];discriminate]].
Qed.
Definition child (a:addr) i : addr := (fst a,i::snd a).
Fixpoint subtree Q c (n:nat) (a:addr) : list addr :=
 a::match n with
    | 0=>[]
    | S k=>flat_map (fun i=>subtree Q c k (child a i)) (indices Q c a)
    end.
Definition places Q c n := flat_map (fun x=>subtree Q c n (x,[])) (verts Q).
Lemma self_subtree Q c n a : In a (subtree Q c n a).
Proof. destruct n;now left. Qed.

Lemma subtree_address Q c n a b (T:In b (subtree Q c n a)) :
 fst b=fst a /\ exists u,snd b=u++snd a.
Proof.
 revert a T. induction n as [|n IH];intros a T.
 - destruct T as [<-|[]];split;[reflexivity|exists [];auto].
 - destruct T as [<-|T];[split;[reflexivity|exists [];auto]|].
   apply in_flat_map in T as [i [_ K]]. destruct (IH _ K) as [X [u D]].
   split;[exact X|]. exists (u++[i]);rewrite <-app_assoc;exact D.
Qed.
Lemma unique_concat {A B:Type} (f:A->list B) (xs:list A)
 (N:NoDup xs) (D:forall x,NoDup (f x))
 (I:forall x y z,In z (f x)-> In z (f y) -> x=y) : NoDup (flat_map f xs).
Proof.
 induction N;cbn;[constructor|]. apply NoDup_app;auto.
 intros z Z K. apply in_flat_map in K as [y [Y L]].
 specialize (I _ _ _ Z L);subst;contradiction.
Qed.
Lemma subtree_once Q c n a : NoDup (subtree Q c n a).
Proof.
 revert a. induction n as [|n IH];intro a.
 - constructor;[intros []|constructor].
 - constructor.
   + intros T. apply in_flat_map in T as [i [_ K]].
     destruct (subtree_address Q c n (child a i) a K) as [_ [u E]].
     apply (f_equal (@length nat)) in E. rewrite length_app in E. cbn in E;lia.
   + apply unique_concat.
     * unfold indices. destruct (openb Q a);[apply seq_NoDup|constructor].
     * intro;apply IH.
     * intros i j b U V.
       destruct (subtree_address Q c n _ _ U) as [_ [p E]],
                (subtree_address Q c n _ _ V) as [_ [q F]].
       assert (M:(p++[i])++snd a=(q++[j])++snd a).
       { rewrite <-!app_assoc;exact (eq_trans (eq_sym E) F). }
       apply app_inv_tail,app_inj_tail in M;exact (proj2 M).
Qed.
Theorem places_once Q c n (g:graph_ok Q) : NoDup (places Q c n).
Proof.
 apply unique_concat;[exact (once g)|intro;apply subtree_once|].
 intros x y z X Y. exact (eq_trans (eq_sym (proj1 (subtree_address Q c n _ _ X)))
                                      (proj1 (subtree_address Q c n _ _ Y))).
Qed.


Lemma subtree_nodes Q c n a b (N:node Q c a) (T:In b (subtree Q c n a)) :
 node Q c b.
Proof.
 revert a N T. induction n as [|n IH];intros a N T.
 - destruct T as [<-|[]];auto.
 - destruct T as [<-|T];auto. apply in_flat_map in T as [i [I K]].
   apply index_spec in I as [A B]. eapply IH;[|exact K].
   destruct a as [x p];exact (grow N A B).
Qed.
Lemma subtree_extend Q c n a b i (T:In b (subtree Q c n a)) (I:In i (indices Q c b)) :
 In (child b i) (subtree Q c (S n) a).
Proof.
 revert a T. induction n as [|n IH];intros a T;right;apply in_flat_map.
 - destruct T as [<-|[]]. exists i;split;[exact I|apply self_subtree].
 - destruct T as [<-|T];[exists i;split;[exact I|apply self_subtree]|].
   apply in_flat_map in T as [j [M K]]. exists j;split;[exact M|exact (IH _ K)].
Qed.
Lemma subtree_mono Q c n k a b (T:In b (subtree Q c n a)) (K:n<=k) :
 In b (subtree Q c k a).
Proof.
 revert a T k K. induction n as [|n IH];intros a T k K.
 - destruct T as [<-|[]];apply self_subtree.
 - destruct T as [<-|T];[apply self_subtree|].
   apply in_flat_map in T as [i [I R]]. destruct k;[lia|].
   right;apply in_flat_map;exists i;split;[exact I|]. apply IH;[exact R|lia].
Qed.
Lemma indexed_address Q c a (N:node Q c a) :
 live Q (fst a) /\ In a (subtree Q c (length (snd a)) (fst a,[])).
Proof.
 induction N as [x X|x p i N [X S] A B].
 - split;[exact X|apply self_subtree].
 - split;[exact X|].
   apply (@subtree_extend Q c (length p) (x,[]) (x,p) i S), index_spec;auto.
Qed.
Lemma node_origin Q c a (N:node Q c a) :
 snd a=[] \/ exists b,label Q (fst a)=inr b.
Proof.
 induction N as [x X|x p i N IH A B];[left;auto|].
 unfold opened in A;cbn in *;tauto.
Qed.
Lemma address_walk ar Q E c (O:object ar Q) (C:classes ar Q E c) a (N:node Q c a) :
 walk (Tgraph Q c) (c (fst a)) (length (snd a)) (cls Q c a).
Proof.
 induction N as [x X|x p i N IH A B].
 - apply stay. change (In (c x) (nodup Nat.eq_dec (map c (verts Q)))). apply nodup_In. now apply in_map.
 - eapply along;[exact IH|]. change (In (nth i (map c (args Q (cls Q c (x,p)))) 0)
     (map c (args Q (cls Q c (x,p))))). apply nth_In;rewrite length_map;exact B.
Qed.
Lemma node_walk ar Q E c (O:object ar Q) (C:classes ar Q E c) x p (N:node Q c (x,p)) :
 walk (Tgraph Q c) (c x) (length p) (cls Q c (x,p)).
Proof. exact (address_walk O C N). Qed.
Theorem node_bound ar Q E c n (O:object ar Q) (C:classes ar Q E c) (S:stop Q c n)
 x p (N:node Q c (x,p)) : length p<=n.
Proof.
 destruct (node_origin N) as [F|[b F]];cbn in F.
 - rewrite F;cbn;lia.
 - destruct (le_lt_dec (length p) n);auto.
   destruct (prefix (node_walk O C N) (i:=n) ltac:(lia)) as [y W].
   contradiction (S x b (proj1 (indexed_address N)) F y W).
Qed.
Theorem places_spec ar Q E c n (O:object ar Q) (C:classes ar Q E c) (S:stop Q c n)
 a : In a (places Q c n) <-> node Q c a.
Proof.
 unfold places;rewrite in_flat_map. split.
 - intros [x [X T]]. exact (@subtree_nodes Q c n (x,[]) a (base Q c x X) T).
 - intro N. destruct a as [x p]. destruct (indexed_address N) as [X K].
   exists x;split;[exact X|].
   exact (@subtree_mono Q c (length p) n (x,[]) (x,p) K (node_bound O C S N)).
Qed.


(* Exact cost. descendants G n x counts all nonempty paths of length
   at most n from x, with one contribution per argument position. *)
Definition total {X:Type} (xs:list X) (f:X->nat) := fold_right (fun x s=>f x+s) 0 xs.
Fixpoint descendants G n x :=
 match n with
 | 0=>0
 | S k=>total (args G x) (fun y=>1+descendants G k y)
 end.
Definition spare Q c n x :=
 match label Q x with
 | inl _=>0
 | inr _=>descendants (Tgraph Q c) n (c x)
 end.
Lemma total_ext {X:Type} xs (f g:X->nat) :
 (forall x,f x=g x) -> total xs f=total xs g.
Proof. intro E;unfold total;induction xs;[reflexivity|cbn;rewrite E,IHxs;reflexivity]. Qed.
Lemma total_map {X Y:Type} (xs:list X) (f:X->Y) (g:Y->nat) :
 total (map f xs) g=total xs (fun x=>g (f x)).
Proof. unfold total;induction xs;[reflexivity|cbn;rewrite IHxs;reflexivity]. Qed.
Lemma concat_size {X Y:Type} (xs:list X) (f:X->list Y) :
 length (flat_map f xs)=total xs (fun x=>length (f x)).
Proof.
 induction xs;[auto|]. cbn [flat_map total fold_right] in *. rewrite length_app,IHxs;auto.
Qed.
Lemma slot_values (xs:list nat) : map (fun i=>nth i xs 0) (seq 0 (length xs))=xs.
Proof.
 apply nth_ext with (d:=nth 0 xs 0) (d':=0).
 - rewrite length_map,length_seq;auto.
 - intros i I. rewrite length_map,length_seq in I.
   rewrite (map_nth (fun i=>nth i xs 0) _ 0),seq_nth by exact I;auto.
Qed.
Lemma slot_sum (xs:list nat) (f:nat->nat) :
 total (seq 0 (length xs)) (fun i=>f (nth i xs 0))=total xs f.
Proof. rewrite <- total_map,slot_values;reflexivity. Qed.

Lemma subtree_size Q c n a (U:opened Q a) :
 length (subtree Q c n a)=1+descendants (Tgraph Q c) n (cls Q c a).
Proof.
 revert a U. induction n as [|n IH];intros a U;[reflexivity|].
 cbn [subtree descendants length]. rewrite concat_size.
 unfold indices;rewrite (proj2 (openb_spec _ _) U).
 match goal with |- ?L = _ => change (L = S (total (map c (args Q (cls Q c a))) (fun y=>1+descendants (Tgraph Q c) n y))) end.
 f_equal. rewrite <- (slot_sum _ (fun y=>1+descendants (Tgraph Q c) n y)),length_map.
 apply total_ext. intro i. apply IH. left;discriminate.
Qed.
Lemma base_size Q c n x : length (subtree Q c n (x,[]))=1+spare Q c n x.
Proof.
 unfold spare;destruct (label Q x) as [a|a] eqn:L.
 - destruct n;[auto|]. cbn [subtree]. unfold indices,openb;cbn [snd fst]. now rewrite L.
 - apply subtree_size. right;exists a;exact L.
Qed.
Theorem places_size Q c n :
 length (places Q c n)=length (verts Q)+total (verts Q) (spare Q c n).
Proof.
 unfold places. rewrite concat_size. generalize (verts Q) as xs. intro xs.
 induction xs as [|x xs IH];[reflexivity|].
 change (length (subtree Q c n (x,[]))+total xs (fun z=>length (subtree Q c n (z,[]))) =
    S (length xs)+(spare Q c n x+total xs (spare Q c n))).
 rewrite (base_size Q c n x),IH;lia.
Qed.

