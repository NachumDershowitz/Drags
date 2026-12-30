(* Four finite spans, over the same signature and index category.
   Symbol 0 is unary and the remaining function symbols are constants.
   All maps use the identity on their actual domain of vertices and pins. *)
Require Import ColBase.
Import ListNotations.
Set Implicit Arguments.

Definition unary (f:nat) := if f =? 0 then 1 else 0.
Definition indices := [0;1;2].
Definition legs : arrows := [(0,1,unitmap);(0,2,unitmap)].
Definition span (S L R:graph) i := match i with 0=>S | 1=>L | _=>R end.

Definition loose (n:nat) (t:nat->nat+nat) :=
 Graph (seq 0 n) t (fun _=>[]) (fun _=>1).
Definition source := loose 1 (fun x=>inr x).
Definition first := loose 1 (fun _=>inl 1).
Definition second := loose 1 (fun _=>inl 2).
Definition distinct_variables := loose 2 (fun x=>inr x).
Definition twins := loose 2 (fun _=>inr 0).
Definition distinct_constants := loose 2 (fun x=>inl (S x)).
Definition circle := Graph [0] (fun _=>inl 0) (fun _=>[0]) (fun _=>1).
Definition branch := Graph [0;1] (fun x=>inl x)
   (fun x=>if x =? 0 then [1] else []) (fun x=>if x =? 0 then 1 else 0).

(* Distinct function labels occur in the same rigid vertex class. *)
Definition rigid_conflict := span source first second.
(* The rigid classes are different, but must have the same value. *)
Definition value_conflict := span distinct_variables distinct_constants twins.
(* The second sprout must agree with the value of the left unary loop. *)
Definition cyclic_span := span source circle twins.
(* The second sprout requires the value of a unary node over a constant. *)
Definition finite_span := span source branch twins.

Lemma loose_good n t (T:forall x a,t x=inl a -> a<>0) :
 object unary (loose n t).
Proof.
 split.
 - constructor.
   + apply seq_NoDup.
   + intros x y X Y;contradiction.
   + reflexivity.
 - split.
   + intros x a X L. unfold unary. rewrite (proj2 (Nat.eqb_neq a 0) (T _ _ L));reflexivity.
   + intros x X. right. exists (Iroot x 0);split;[split;[exact X|exact (Nat.lt_0_succ 0)]|auto].
Qed.
Lemma source_good : object unary source.
Proof. apply loose_good;intros;discriminate. Qed.
Lemma first_good : object unary first.
Proof. apply loose_good;intros x a H;inversion H;lia. Qed.
Lemma second_good : object unary second.
Proof. apply loose_good;intros x a H;inversion H;lia. Qed.
Lemma variables_good : object unary distinct_variables.
Proof. apply loose_good;intros;discriminate. Qed.
Lemma twins_good : object unary twins.
Proof. apply loose_good;intros;discriminate. Qed.
Lemma constants_good : object unary distinct_constants.
Proof. apply loose_good;intros x a H;inversion H;lia. Qed.
Lemma circle_good : object unary circle.
Proof.
 split.
 - constructor.
   + repeat constructor;simpl;tauto.
   + intros x y X Y;exact Y.
   + intros;discriminate.
 - split.
   + intros x a X E;inversion E;reflexivity.
   + intros x X;left;split;[exact X|exists 0;reflexivity].
Qed.
Lemma branch_good : object unary branch.
Proof.
 split.
 - constructor.
   + repeat constructor;simpl;intuition discriminate.
   + intros x y X Y. change (In y (if x =? 0 then [1] else [])) in Y.
     destruct (x =? 0);[right;exact Y|contradiction].
   + intros;discriminate.
 - split.
   + intros x a X E;injection E as T. subst a. destruct x;reflexivity.
   + intros x X;left;split;[exact X|exists x;reflexivity].
Qed.

Lemma span_good S L R (s:object unary S) (l:object unary L) (r:object unary R) :
 okobjs unary indices (span S L R).
Proof. intros [|[|i]] _;auto. Qed.
Lemma legs_good S L R (l:arrow S L unitmap) (r:arrow S R unitmap) :
 okds indices (span S L R) legs.
Proof.
 intros i j a [H|[H|[]]];inversion H;subst;split;[simpl;auto|split;[simpl;auto|exact l]|simpl;auto|split;[simpl;auto|exact r]].
Qed.
Lemma points_into n G (O:object unary G)
 (U:forall x,x<n -> live G x /\ 0<roots G x) :
 arrow (loose n (fun x=>inr x)) G unitmap.
Proof.
 assert (F:forall x,live (loose n (fun x=>inr x)) x -> live G x /\ 0<roots G x).
 { intros x X. apply U. apply in_seq in X;lia. }
 constructor.
 - intros x X;exact (proj1 (F _ X)).
 - intros x [_ [a E]];discriminate.
 - reflexivity.
 - intros [x i|x i] [X I].
   + change (i<0) in I;lia.
   + change (i<1) in I. destruct (F _ X) as [Y L].
     change (live G x /\ i<roots G x). split;auto;lia.
 - intros [x i|x i] [X I];[change (i<0) in I;lia|reflexivity].
 - intros x y a X Y E H. change ((inr x:nat+nat)=inr a) in E.
   inversion E;inversion H;subst. apply bisim_refl;[exact (proj1 O)|apply F;auto].
Qed.


Lemma one_target G (O:object unary G) (X:live G 0) (Y:0<roots G 0) :
 arrow source G unitmap.
Proof.
 apply points_into;auto. intros x L. assert (x=0) by lia. subst;auto.
Qed.
Lemma loose_targets n t (O:object unary (loose n t)) :
 arrow (loose n (fun x=>inr x)) (loose n t) unitmap.
Proof.
 apply points_into;auto. intros x U. split.
 - apply in_seq;lia.
 - exact (Nat.lt_0_succ 0).
Qed.

Theorem rigid_objects : okobjs unary indices rigid_conflict.
Proof. exact (span_good source_good first_good second_good). Qed.
Theorem rigid_maps : okds indices rigid_conflict legs.
Proof. exact (legs_good (loose_targets first_good) (loose_targets second_good)). Qed.
Theorem value_objects : okobjs unary indices value_conflict.
Proof. exact (span_good variables_good constants_good twins_good). Qed.
Theorem value_maps : okds indices value_conflict legs.
Proof. exact (legs_good (loose_targets constants_good) (loose_targets twins_good)). Qed.
Theorem cyclic_objects : okobjs unary indices cyclic_span.
Proof. exact (span_good source_good circle_good twins_good). Qed.
Theorem cyclic_maps : okds indices cyclic_span legs.
Proof.
 apply legs_good;apply one_target;first [apply circle_good|apply twins_good|now left|exact (Nat.lt_0_succ 0)].
Qed.
Theorem finite_objects : okobjs unary indices finite_span.
Proof. exact (span_good source_good branch_good twins_good). Qed.
Theorem finite_maps : okds indices finite_span legs.
Proof.
 apply legs_good;apply one_target;first [apply branch_good|apply twins_good|now left|exact (Nat.lt_0_succ 0)].
Qed.

