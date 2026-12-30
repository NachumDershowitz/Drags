(* Ghost vertices k+1,...,k+o are the equally labeled companions of
   the first sprout. Only vertex 0 and its root occur in both arms.
   This numbering makes all three embeddings literal on the nose. *)
Require Export ColBase ColExamples ColFactor ColExpand.
Import ListNotations.
Set Implicit Arguments.

Definition ranks (d:nat) (_:nat):=d.
Definition symbol k x : nat+nat := if x <? k then inl 0 else inr x.
Definition children d k x := if x <? k then repeat (S x) d else [].
Definition supply k x:=if (x =? 0) || (k <? x) then 1 else 0.
Definition provisional d k o :=
 Graph (seq 0 (S k+o)) (symbol k) (children d k) (supply k).
Definition chain d k := provisional d k 0.
Definition bunch k o :=
 Graph (0::seq (S k) o) (fun _=>inr 0) (fun _=>[]) (fun _=>1).
Definition diagram d k o := span source (chain d k) (bunch k o).
Definition admissible d k := 0<d \/ k=0.

Lemma provisional_live d k o x : live (provisional d k o) x <-> x<=k+o.
Proof. change (In x (seq 0 (S k+o)) <-> x<=k+o). rewrite in_seq;lia. Qed.
Lemma chain_live d k x : live (chain d k) x <-> x<=k.
Proof. unfold chain;rewrite provisional_live;lia. Qed.
Lemma bunch_live k o x : live (bunch k o) x <-> x=0 \/ (k<x /\ x<=k+o).
Proof. change ((0=x \/ In x (seq (S k) o)) <-> x=0 \/ (k<x /\ x<=k+o)). rewrite in_seq;lia. Qed.
Lemma source_live x : live source x <-> x=0.
Proof. change (In x (seq 0 1) <-> x=0). rewrite in_seq;lia. Qed.
Lemma supply_pos k x : 0<supply k x <-> x=0 \/ k<x.
Proof.
 unfold supply. destruct (x =? 0) eqn:J.
 - apply Nat.eqb_eq in J;cbn;lia.
 - apply Nat.eqb_neq in J;cbn [orb]. destruct (k <? x) eqn:T;[apply Nat.ltb_lt in T|apply Nat.ltb_ge in T];lia.
Qed.
Lemma provisional_op d k o x : internal (provisional d k o) x <-> x<k.
Proof.
 unfold internal;rewrite provisional_live.
 change (x<=k+o /\ (exists a,symbol k x=inl a) <-> x<k).
 unfold symbol;destruct (x <? k) eqn:X.
 - apply Nat.ltb_lt in X. split;[auto|intro;split;[lia|exists 0;auto]].
 - apply Nat.ltb_ge in X. split;[intros [_ [a N]];discriminate|lia].
Qed.
Lemma provisional_good d k o (D:admissible d k) :
 object (ranks d) (provisional d k o).
Proof.
 split.
 - constructor.
   + apply seq_NoDup.
   + intros x y X Y. change (In y (children d k x)) in Y. unfold children in Y.
     destruct (x <? k) eqn:L;[|contradiction]. apply Nat.ltb_lt in L.
     apply repeat_spec in Y. apply provisional_live;lia.
   + intros x a X L. change (symbol k x=inr a) in L.
     change (children d k x=[]). unfold children,symbol in *.
     destruct (x <? k);[discriminate|auto].
 - split.
   + intros x a X L. change (symbol k x=inl a) in L.
     change (length (children d k x)=d). unfold children,symbol in *.
     destruct (x <? k);[apply repeat_length|discriminate].
   + intros x X. destruct (lt_dec x k) as [L|L];[left;now apply provisional_op|right].
     destruct (Nat.eq_dec x 0) as [E|E].
     * exists (Iroot x 0);split;[split;[auto|apply supply_pos;auto]|auto].
     * destruct (Nat.eq_dec x k) as [J|J].
       -- subst x. destruct k as [|k];[lia|]. exists (Iedge k 0).
          assert (T:children d (S k) k=repeat (S k) d).
          { unfold children. rewrite (proj2 (Nat.ltb_lt _ _) (Nat.lt_succ_diag_r _));auto. }
          split;[split;[apply provisional_live;lia|]|].
          ++ change (0<length (children d (S k) k)). rewrite T,repeat_length. unfold admissible in D;lia.
          ++ change (nth 0 (children d (S k) k) 0=S k). rewrite T. destruct d;[unfold admissible in D;lia|auto].
       -- exists (Iroot x 0);split;[split;[auto|apply supply_pos;lia]|auto].
Qed.
Lemma sprout_object d (l:list nat) (N:NoDup l) (f:nat->nat): 
 object (ranks d) (Graph l (fun x=>inr (f x)) (fun _=>[]) (fun _=>1)).
Proof.
 split;[constructor;auto;intros;contradiction|].
 split;[intros;discriminate|]. intros x X. right. exists (Iroot x 0).
 split;[split;[exact X|exact (Nat.lt_0_succ _)]|auto].
Qed.
Lemma center_object d : object (ranks d) source.
Proof. apply sprout_object,seq_NoDup. Qed.
Lemma bunch_object d k o : object (ranks d) (bunch k o).
Proof. apply sprout_object. constructor;[rewrite in_seq;lia|apply seq_NoDup]. Qed.
Lemma diagram_objects d k o (D:admissible d k) :
 okobjs (ranks d) indices (diagram d k o).
Proof.
 intros [|[|i]] _;[apply center_object|apply provisional_good;auto|apply bunch_object].
Qed.
Lemma from_center G (O:graph_ok G) (U:live G 0) (T:0<roots G 0) : arrow source G unitmap.
Proof.
 constructor.
 - intros x X;apply source_live in X;subst;auto.
 - intros x [_ [a E]];discriminate.
 - reflexivity.
 - intros [x i|x i] [X I].
   + change (i<0) in I;lia.
   + apply source_live in X;subst. change (i<1) in I. split;[auto|change (i<roots G 0);lia].
 - intros [x i|x i] [X I];[change (i<0) in I;lia|reflexivity].
 - intros x y a X Y E H. apply source_live in X,Y;subst;apply bisim_refl;auto.
Qed.
Lemma diagram_maps d k o (D:admissible d k) : okds indices (diagram d k o) legs.
Proof.
 apply legs_good.
 - apply from_center;[exact (proj1 (provisional_good 0 D))|apply chain_live;lia|apply supply_pos;auto].
 - apply from_center;[exact (proj1 (bunch_object d k o))|apply bunch_live;auto|exact (Nat.lt_0_succ _)].
Qed.

Definition embed_all : family:=fun _=>unitmap.
Definition same_v (x y:dv):=Nat.eqb (snd x) (snd y).
Definition same_p (x y:dp):=if pin_eq (snd x) (snd y) then true else false.
Lemma same_p_spec x y : same_p x y=true <-> snd x=snd y.
Proof. unfold same_p;destruct (pin_eq _ _);intuition discriminate. Qed.
Lemma same_v_spec x y : same_v x y=true <-> snd x=snd y.
Proof. apply Nat.eqb_eq. Qed.
Lemma sprout_rigid G Q (g:graph_ok G)
 (A:forall x,live G x->live Q x /\ roots G x<=roots Q x)
 (B:forall x,live G x->exists t,label G x=inr t) : rigid G Q unitmap.
Proof.
 apply (@assemble G Q unitmap g).
 - intros x X;exact (proj1 (A _ X)).
 - intros x [X [t L]]. destruct (B x X) as [y Y];congruence.
 - reflexivity.
 - intros x k [U I]. split;[split;[exact (proj1 (A _ U))|]|reflexivity].
   change (k<roots Q x). pose proof (proj2 (A _ U));lia.
Qed.

Section Span.
Context {d k o:nat} (D:admissible d k).
Let Q:=provisional d k o.
Let A:=diagram d k o.
Lemma embeddings i (I:In i indices) : rigid (A i) Q (embed_all i).
Proof.
 destruct i as [|[|i]].
 - apply (@sprout_rigid source Q (proj1 source_good)).
   + intros x X. apply source_live in X;subst. split;[apply provisional_live;lia|reflexivity].
   + intros;exists x;auto.
 - apply (@assemble (chain d k) Q unitmap (proj1 (provisional_good 0 D))).
   + intros x X. apply chain_live in X;apply provisional_live;cbn [cv unitmap fst];lia.
   + intros x X. split;[reflexivity|]. change (children d k x=map (fun i=>i) (children d k x)).
     rewrite map_id;auto.
   + reflexivity.
   + intros x i [X K]. split;[split;[apply chain_live in X;apply provisional_live;lia|exact K]|reflexivity].
 - apply (@sprout_rigid (bunch k o) Q (proj1 (bunch_object d k o))).
   + intros x X. apply bunch_live in X. split;[apply provisional_live;lia|].
     change (1<=supply k x). apply supply_pos;lia.
   + intros;exists 0;auto.
Qed.
Lemma first_closed : rigid_closed indices A legs same_v same_p.
Proof.
 constructor.
 - constructor;intros;rewrite same_v_spec in *;congruence.
 - constructor;intros;rewrite same_p_spec in *;congruence.
 - intros i j a [H|[H|[]]];inversion H;subst;intros;apply same_v_spec;reflexivity.
 - intros i j a [H|[H|[]]];inversion H;subst;intros;apply same_p_spec;reflexivity.
 - intros [i p] [j q] [I X] [J Y] H;apply same_p_spec in H;apply same_v_spec;cbn [fst snd taghead] in *.
   subst q. exact (eq_trans (eq_sym (rh (embeddings I) p X)) (rh (embeddings J) p Y)).
 - intros i x a j y b X Y H. apply same_p_spec in H. inversion H. split;[auto|apply same_v_spec;auto].
 - intros i x j y I J X Y H. apply same_v_spec in H;cbn in H;subst y.
   split.
   + exact (eq_trans (eq_sym (proj1 (ri (embeddings I) X))) (proj1 (ri (embeddings J) Y))).
   + intros;apply same_p_spec;auto.
Qed.
Lemma first_quotient : quotient (ranks d) indices A same_v same_p Q embed_all.
Proof.
 constructor.
 - exact (provisional_good o D).
 - exact embeddings.
 - intros;apply iff_sym,same_v_spec.
 - intros;apply iff_sym,same_p_spec.
 - intros x X. apply provisional_live in X. destruct (le_dec x k).
   + exists (1,x);split;[split;[now right;left|apply chain_live;cbn [snd];lia]|reflexivity].
   + exists (2,x);split;[split;[now right;right;left|apply bunch_live;cbn [snd];lia]|reflexivity].
 - intros x i [X K]. apply provisional_live in X. destruct (le_dec x k).
   + exists (1,Iroot x i);split;[split;[now right;left|split;[apply chain_live;cbn [snd];lia|exact K]]|reflexivity].
   + exists (2,Iroot x i);split;[split;[now right;right;left|split;[apply bunch_live;cbn [snd];lia|]]|reflexivity].
     change (i<1). change (i<supply k x) in K. unfold supply in K. destruct (_ || _);lia.
 - intros x X. apply provisional_op in X. exists 1,x;split;[now right;left|split;[apply provisional_op;auto|auto]].
 - intros x y a _ _ L N. change (symbol k x=inr a) in L. change (symbol k y=inr a) in N.
   unfold symbol in *. destruct (x <? k),(y <? k);congruence.
Qed.

Lemma overlap i j x (I:In i indices) (J:In j indices)
 (U:live (A i) x) (V:live (A j) x):i=j \/ x=0.
Proof.
 destruct I as [<-|[<-|[<-|[]]]], J as [<-|[<-|[<-|[]]]];auto;
 try (right;apply source_live;assumption);
 first [apply bunch_live in U;apply chain_live in V;lia|apply bunch_live in V;apply chain_live in U;lia].
Qed.
Lemma overlap_pin i j p (I:In i indices) (J:In j indices)
 (U:valid (A i) p) (V:valid (A j) p):i=j \/ valid source p.
Proof.
 destruct p as [x a|x a].
 - assert (L:forall r,In r indices->valid (A r) (Iedge x a)->r=1).
   { intros r [<-|[<-|[<-|[]]]] [_ T];try reflexivity;change (a<0) in T;lia. }
   left;exact (eq_trans (L _ I U) (eq_sym (L _ J V))).
 - destruct U as [U R],V as [V B].
   destruct (@overlap i j x I J U V) as [L|L];[auto|subst x]. right. split;[apply source_live;auto|].
   destruct I as [<-|[<-|[<-|[]]]];exact R.
Qed.
Lemma equality_at_center H f (Z:cone (ranks d) indices A (given legs) H f)
 i (I:In i indices) : same source (f i) (f 0).
Proof.
 destruct I as [<-|I];[split;auto|].
 assert (E:given legs 0 i unitmap) by (destruct I as [<-|[<-|[]]];unfold given,legs;simpl;auto).
 exact (proj2 (proj2 Z) 0 i unitmap (or_introl eq_refl) (or_intror I) E
     (proj2 (proj2 (diagram_maps o D E)))).
Qed.
Lemma first_forced : forced (ranks d) indices A legs same_v same_p.
Proof.
 intros H f Z. split.
 - intros [i x] [j y] [I X] [J Y] H0;apply same_v_spec in H0;cbn [fst snd] in *;subst y.
   destruct (@overlap i j x I J X Y) as [E|E];[subst;auto|subst x].
   assert (V:live source 0) by (apply source_live;auto).
   exact (eq_trans (proj1 (equality_at_center Z I) _ V)
        (eq_sym (proj1 (equality_at_center Z J) _ V))).
 - intros [i x] [j y] [I X] [J Y] H0;apply same_p_spec in H0;cbn [fst snd] in *;subst y.
   destruct (@overlap_pin i j x I J X Y) as [E|V];[subst;auto|].
   exact (eq_trans (proj2 (equality_at_center Z I) _ V)
        (eq_sym (proj2 (equality_at_center Z J) _ V))).
Qed.
End Span.
