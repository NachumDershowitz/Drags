(* Parametric extremal spans for the finite-colimit size bound. *)
Require Export ColConclusions ColSharpSpan ColArithmetic.
Import ListNotations.
Set Implicit Arguments.
Definition project k x := if x <=? k then x else 0.
Lemma project_le k x (X:x<=k):project k x=x.
Proof. unfold project;rewrite (proj2 (Nat.leb_le _ _) X);auto. Qed.
Lemma project_gt k x (X:k<x):project k x=0.
Proof. unfold project;rewrite (proj2 (Nat.leb_gt _ _) X);auto. Qed.
Lemma project_bound k x:project k x<=k.
Proof. destruct (le_dec x k);[rewrite project_le|rewrite project_gt];lia. Qed.
Lemma project_bunch k o x (X:live (bunch k o) x):project k x=0.
Proof. apply bunch_live in X. destruct X as [->|[L _]];[apply project_le;lia|apply project_gt;auto]. Qed.
Lemma total_const {T:Type} (f:T->nat) (l:list T) z
 (C:forall x,In x l->f x=z) : ColPaths.total l f=length l*z.
Proof.
 unfold ColPaths.total. induction l as [|x t IH];auto. cbn. rewrite (C x (or_introl eq_refl)),IH;auto.
 intros u M;apply C;now right.
Qed.
Lemma total_join {T:Type} (f:T->nat) (l r:list T) :
 ColPaths.total (l++r) f=ColPaths.total l f+ColPaths.total r f.
Proof. unfold ColPaths.total. induction l;cbn;[auto|lia]. Qed.

Section Count.
Variables d k o:nat.
Let Q:=provisional d k o.
Let A:=diagram d k o.
Let J:=ColExamples.indices.
Let E:=requirements J A embed_all.
Let c:=project k.
Let G:=Tgraph Q c.
Lemma value_classes : classes (ranks d) Q E c.
Proof.
 constructor.
 - intros x X. apply provisional_live;unfold c;pose proof (project_bound k x);lia.
 - intros x X. apply project_le,project_bound.
 - intros x y M. apply req_spec in M as (i&u&v&a&I&U&V&L&B&<-&<-).
   change (project k u=project k v).
   destruct I as [<-|[<-|[<-|[]]]].
   + apply source_live in U,V;congruence.
   + change (symbol k u=inr a) in L. change (symbol k v=inr a) in B. unfold symbol in *.
     destruct (u <? k),(v <? k);congruence.
   + rewrite (@project_bunch k o u U),(@project_bunch k o v V);auto.
 - intros x X. apply provisional_op in X;unfold c;rewrite project_le by lia;auto.
 - intros H m Z M R x X. destruct (le_dec x k) as [L|L].
   + unfold c;rewrite project_le by lia. apply bisim_refl;[exact (proj1 Z)|exact (v_live M x X)].
   + unfold c;rewrite project_gt by lia. apply R. apply req_spec.
     exists 2,x,0,0. split;[now right;right;left|].
     split;[apply bunch_live;apply provisional_live in X;lia|].
     split;[apply bunch_live;auto|repeat split;auto].
Qed.
Lemma class_successors x :
 args G x=if x <? k then repeat (S x) d else [].
Proof.
 change (map (project k) (children d k x)=if x <? k then repeat (S x) d else []).
 unfold children. destruct (x <? k) eqn:M;[|auto]. apply Nat.ltb_lt in M.
 rewrite map_repeat,project_le;auto.
Qed.
Lemma bounded_walk x n y (L:x<=k) (W:walk G x n y):x+n=y /\ y<=k.
Proof.
 induction W as [U|i t y W [I T] R];[lia|].
 rewrite class_successors in R. destruct (t <? k) eqn:B;[|contradiction].
 apply Nat.ltb_lt in B;apply repeat_spec in R;lia.
Qed.
Lemma enough : stop Q c (S k).
Proof.
 intros x a X B y W. destruct (bounded_walk (project_bound k x) W);lia.
Qed.
Lemma subcost x n (L:x<=k) (M:k<=x+n):
 descendants G n x=geometric d (k-x).
Proof.
 revert x L M. induction n as [|n IH];intros x L M.
 - replace (k-x) with 0 by lia;reflexivity.
 - cbn [descendants];rewrite class_successors.
   destruct (x <? k) eqn:Z.
   + apply Nat.ltb_lt in Z. replace (k-x) with (S (k-S x)) by lia.
     cbn [geometric]. rewrite (@total_const _ _ _ (1+geometric d (k-S x))).
     * now rewrite repeat_length.
     * intros y Y. apply repeat_spec in Y. subst y. rewrite IH;auto;lia.
   + apply Nat.ltb_ge in Z. replace (k-x) with 0 by lia;reflexivity.
Qed.
Lemma cheap x (X:In x (seq 0 (S k))) : spare Q c (S k) x=0.
Proof.
 apply in_seq in X. unfold spare. change (match symbol k x with
 | inl _=>0| inr _=>descendants G (S k) (project k x) end=0).
 unfold symbol;destruct (x <? k) eqn:L;auto. apply Nat.ltb_ge in L.
 rewrite project_le by lia. rewrite subcost by lia. replace (k-x) with 0 by lia;auto.
Qed.
Lemma full_cost x (X:In x (seq (S k) o)) : spare Q c (S k) x=geometric d k.
Proof.
 apply in_seq in X. unfold spare. change (match symbol k x with
 | inl _=>0| inr _=>descendants G (S k) (project k x) end=geometric d k).
 unfold symbol;rewrite (proj2 (Nat.ltb_ge x k) ltac:(lia)),project_gt by lia.
 rewrite subcost by lia. now rewrite Nat.sub_0_r.
Qed.
Lemma exact_cost :
 @cardinality Q c (S k)=S k+o+o*geometric d k.
Proof.
 unfold cardinality. change (length (seq 0 (S k+o))+ColPaths.total (seq 0 (S k+o)) (spare Q c (S k))=S k+o+o*geometric d k).
 rewrite length_seq,seq_app,total_join. replace (0+S k) with (S k) by lia.
 rewrite (@total_const _ _ _ 0 cheap),(@total_const _ _ _ _ full_cost),!length_seq;lia.
Qed.

Hypothesis D:admissible d k.
Theorem span_colimit :
 exists P f,colim (ranks d) J A (given legs) P f /\
 length (verts P)=S k+o+o*geometric d k.
Proof.
 assert (M:quotient (ranks d) J A same_v same_p Q embed_all) by (apply first_quotient;auto).
 pose proof (exp_colimit (diagram_objects o D) (first_closed D) (first_forced D) M
    value_classes (places_once c _ (proj1 (qo M)))
     (places_spec (qo M) value_classes enough)) as U.
 eexists; eexists. split;[exact U|]. exact (eq_trans (@construction_size Q c (S k)) exact_cost).
Qed.
Theorem span_minimum H f (W:weak (ranks d) J A (given legs) H f) :
 S k+o+o*geometric d k<=length (verts H).
Proof.
 destruct span_colimit as (P&g&U&I). rewrite <-I. exact (weak_minimum U W).
Qed.
End Count.
