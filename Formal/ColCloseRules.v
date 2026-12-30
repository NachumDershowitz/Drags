(* Finite clause combinators and the equivalence axioms. *)
From Coq Require Import List Bool Arith Lia.
Require Import ColCloseHorn.
Import ListNotations.
Set Implicit Arguments.

Section Combinators.
Context {X:Type}.
Implicit Types (P:X->Prop) (xs ys:list (@clause X)).
Definition assert_fact (x:X) : list (@clause X) := [([],x)].
Definition implies (a b:X) : list (@clause X) := [([a],b)].
Definition combine (a b c:X) : list (@clause X) := [([a;b],c)].

Lemma models_app xs ys P : models (xs++ys) P <-> models xs P /\ models ys P.
Proof.
 unfold models;split.
 - intros M;split;intros c I A;apply M;auto;apply in_app_iff;auto.
 - intros [M N] c I A. apply in_app_iff in I as [I|I];auto.
Qed.
Lemma models_empty P : models [] P.
Proof. intros c [];auto. Qed.
Lemma models_flat {Y:Type} (l:list Y) (f:Y->list (@clause X)) P :
 models (flat_map f l) P <-> forall y,In y l -> models (f y) P.
Proof.
 split.
 - intros M y Y0 c I A. apply M;auto. apply in_flat_map;exists y;auto.
 - intros M c I A. apply in_flat_map in I as [y [U W]]. exact (M y U c W A).
Qed.
Lemma models_assert a P : models (assert_fact a) P <-> P a.
Proof.
 split.
 - intro M. apply (M ([],a));[now left|intros x []].
 - intros M c [<-|[]] _;exact M.
Qed.
Lemma models_implies a b P : models (implies a b) P <-> (P a->P b).
Proof.
 split.
 - intros M T. apply (M ([a],b));[now left|intros x [<-|[]];auto].
 - intros M c [<-|[]] A. apply M,A;now left.
Qed.
Lemma models_combine a b c P : models (combine a b c) P <-> (P a->P b->P c).
Proof.
 split.
 - intros M T U. apply (M ([a;b],c));[now left|intros x [<-|[<-|[]]];auto].
 - intros M d [<-|[]] A. apply M;apply A;[now left|now right;left].
Qed.

Section Equivalence.
Context {Y:Type}.
Variable all:list Y.
Variable tag:Y->Y->X.
Definition eq_rules :=
 flat_map (fun x=>assert_fact (tag x x)) all ++
 flat_map (fun x=>flat_map (fun y=>implies (tag x y) (tag y x)) all) all ++
 flat_map (fun x=>flat_map (fun y=>flat_map (fun z=>
    combine (tag x y) (tag y z) (tag x z)) all) all) all.

Lemma eq_rules_spec P :
 models eq_rules P <->
 (forall x,In x all -> P (tag x x)) /\
 (forall x y,In x all ->In y all ->P (tag x y)->P (tag y x)) /\
 (forall x y z,In x all ->In y all ->In z all ->P (tag x y)->P (tag y z)->P (tag x z)).
Proof.
 unfold eq_rules. rewrite !models_app. split.
 - intros [R [S T]]. split.
   + intros x I. apply models_assert. now apply (proj1 (models_flat _ _ _) R x I).
   + split.
     * intros x y I J. apply models_implies.
       apply (proj1 (models_flat _ _ _) (proj1 (models_flat _ _ _) S x I) y J).
     * intros x y z I J K. apply models_combine.
       apply (proj1 (models_flat _ _ _)
         (proj1 (models_flat _ _ _) (proj1 (models_flat _ _ _) T x I) y J) z K).
 - intros [R [S T]]. split.
   + apply models_flat;intros x I. apply models_assert,R,I.
   + split.
     * apply models_flat;intros x I. apply models_flat;intros y J.
       apply models_implies,S;auto.
     * apply models_flat;intros x I. apply models_flat;intros y J.
       apply models_flat;intros z K. apply models_combine,T;auto.
Qed.

Lemma eq_kernel {Z:Type} P (f:Y->Z) (T:forall x y,P (tag x y)<->f x=f y) :
 models eq_rules P.
Proof.
 apply eq_rules_spec;split.
 - intros;apply T;auto.
 - split;[intros x y I J U|intros x y z I J K U V];apply T;
    apply T in U;[auto|apply T in V;congruence].
Qed.
End Equivalence.
End Combinators.
