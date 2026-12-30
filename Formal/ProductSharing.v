(* Lemma 50 and the per-variable sufficient condition in Theorem 61.
   Product.product permits arbitrary carrier enumerations. *)
From Coq Require Import List Arith Lia Bool Sorting.Permutation.
Require Import Sharing Sums Product.
Import ListNotations.
Set Implicit Arguments.

Lemma product_realization ar D E G W R
   (g:Wiring.Good ar G) (A:union D E G)
   (w:Wiring.valid G W) (P:product ar D E W R) :
   sharing (output G W) R.
Proof.
  destruct P as [r [S [s [U [_ [V B]]]]]].
  pose proof (wf_from_signature g) as gg.
  pose proof (union_unique gg (wf_from_signature s) A U) as E1.
  destruct (data_trans (data_output g s E1 w V) B) as [L F].
  apply (Prop13_equimorphism (output_ok gg w)).
  exists (fun x=>x). split.
  - rewrite map_id. apply NoDup_Permutation;
      [apply (once (output_ok gg w))|apply (once (wf_from_signature r))|exact L].
  - intros x X. rewrite map_id. specialize (F x X). tauto.
Qed.

Theorem Lemma50 ar D E D' E' S T W V R R'
  (s:Wiring.Good ar S) (t:Wiring.Good ar T)
  (A:union D E S) (B:union D' E' T)
  (P:product ar D E W R) (Q:product ar D' E' V R')
  (X:sharing S T) (w:Wiring.valid S W) (v:Wiring.valid T V)
  (c:coherent S W) (d:coherent T V)
  (m:same_labels S T W V) (a:pointed S T W V \/ matches S T W V)
  (b:forall x, live (normal (output S W)) x ->
       class_debit (output S W) S W x = class_debit (output S W) T V x) :
  sharing R R'.
Proof.
  eapply sharing_trans; [apply sharing_sym;exact (product_realization s A w P)|].
  eapply sharing_trans; [exact (Lemma49_by_class s t w v c d m X a b)|].
  exact (product_realization t B v Q).
Qed.

Definition variable_number G x :=
   match label G x with inr a=>a | inl _=>0 end.
Definition variables_bound G W :=
   nodup Nat.eq_dec (map (variable_number G)
      (filter (fun x=>negb (keep W x)) (verts G))).
Definition predecessors_of G a :=
   Wiring.vsum (verts G)
     (fun x=>if tag_eq (label G x) (inr a) then Wiring.pred G x else 0).
Definition per_variable G H W :=
   forall a, bound G W (inr a) -> predecessors_of G a=predecessors_of H a.
Definition contribution G W (p:nat->bool) a x :=
  if negb (keep W x) && p (resolve G W x) && (variable_number G x =? a)
  then Wiring.pred G x else 0.
Definition by_variable G W p a := Wiring.vsum (verts G) (contribution G W p a).

Lemma bound_origin G W (w:Wiring.valid G W) x :
    keep W x=false -> label G x=inr (variable_number G x).
Proof.
  intro K. apply Wiring.keep_iff in K. destruct K as [y E].
  destruct (Wiring.typed (proj1 w) x E) as [_ [[a L] _]].
  change (label G x=inr a) in L. unfold variable_number. now rewrite L.
Qed.
Lemma origin_variable G W x : live G x -> keep W x=false ->
  In (variable_number G x) (variables_bound G W).
Proof.
  intros X K. unfold variables_bound. rewrite nodup_In.
  apply in_map,filter_In. now rewrite K.
Qed.
Lemma variable_origin G W (w:Wiring.valid G W) a :
  In a (variables_bound G W) -> bound G W (inr a).
Proof.
  unfold variables_bound. rewrite nodup_In,in_map_iff.
  intros [x [<- K]]. apply filter_In in K.
  rewrite negb_true_iff in K. exists x. split; [tauto|].
  split; [exact (bound_origin w x (proj2 K))|tauto].
Qed.

Lemma variable_split G W p l (L:NoDup l)
    (cover:forall x, live G x -> keep W x=false -> In (variable_number G x) l) :
  debits G W p = Wiring.vsum l (by_variable G W p).
Proof.
  unfold by_variable,debits. rewrite vsum_swap. apply Wiring.vsum_ext. intros x X.
  unfold contribution. destruct (keep W x) eqn:K.
  - simpl. symmetry. apply Wiring.vsum_zero.
  - pose proof (vsum_indicator _ (fun _=>p (resolve G W x)) (Wiring.pred G x)
                    L (cover x X K)) as E.
    simpl. symmetry. exact E.
Qed.

Lemma one_variable G W p a (w:Wiring.valid G W) (c:coherent G W) (z:nat)
  (Z:live G z) (R:label G z=inr a) (K:keep W z=false) (test:bool)
  (constant:forall x,live G x -> label G x=inr a -> p (resolve G W x)=test) :
  by_variable G W p a=if test then predecessors_of G a else 0.
Proof.
  transitivity (Wiring.vsum (verts G) (fun x=>
    if test then (if tag_eq (label G x) (inr a) then Wiring.pred G x else 0) else 0)).
  - apply Wiring.vsum_ext. intros x X. unfold contribution.
    destruct (tag_eq (label G x) (inr a)) as [E|E].
    + rewrite (proj1 c x z X Z (eq_trans E (eq_sym R))),K,(constant x X E).
      unfold variable_number. rewrite E,Nat.eqb_refl. now destruct test.
    + destruct (keep W x) eqn:J; [now destruct test|].
      assert (A:variable_number G x<>a).
      { intro H. apply E. rewrite <-H. exact (bound_origin w x J). }
      rewrite (proj2 (Nat.eqb_neq _ _) A), andb_false_r. now destruct test.
  - destruct test;[reflexivity|apply Wiring.vsum_zero].
Qed.

Theorem variable_charges G H W U (g:graph_ok G) (h:graph_ok H)
   (w:Wiring.valid G W) (u:Wiring.valid H U)
   (c:coherent G W) (d:coherent H U) (m:same_labels G H W U)
   (e:equal_values G H) (a:pointed G H W U \/ matches G H W U)
   (b:per_variable G H W) : same_charges G H W U.
Proof.
  intros p q R. pose proof (proj1 (Lemma49_values g h w u c d m e a)) as P.
  assert (L:NoDup (variables_bound G W)) by apply NoDup_nodup.
  assert (K:forall y, live H y -> keep U y=false ->
               In (variable_number H y) (variables_bound G W)).
  { intros y Y N.
    assert (F:bound H U (inr (variable_number H y))) by
      (exists y;split;[assumption|split;[exact (bound_origin u y N)|assumption]]).
    apply m in F. destruct F as [x [X [E J]]].
    pose proof (origin_variable G W x X J) as T.
    unfold variable_number in T at 1. now rewrite E in T. }
  rewrite (variable_split G W p L (origin_variable G W)),(variable_split H U q L K).
  apply Wiring.vsum_ext. intros z Z. pose proof (variable_origin w _ Z) as A.
  pose proof (b _ A) as B. pose proof (proj1 (m _) A) as F.
  destruct A as (x & X & E & N),F as (y & Y & J & M).
  assert (T:forall i,live G i -> label G i=inr z -> p (resolve G W i)=q (resolve H U y)).
  { intros i I D. apply R,P. exact (sprouts_match g h i y I Y D J). }
  assert (U':forall j,live H j -> label H j=inr z -> q (resolve H U j)=q (resolve H U y)).
  { intros j K' D. rewrite <- (T x X E). symmetry. apply R,P.
    exact (sprouts_match g h x j X K' E D). }
  rewrite (one_variable _ w c x X E N T),(one_variable _ u d y Y J M U'),B. reflexivity.
Qed.

Theorem Theorem61_per_variable ar D E D' E' S T I J W V R R'
 (d:graph_ok D) (e:graph_ok E) (d':graph_ok D') (e':graph_ok E')
 (s:Wiring.Good ar S) (t:Wiring.Good ar T) (i:graph_ok I) (j:graph_ok J)
 (A:union D E S) (B:union D' E' T) (K:overlap D E I) (L:overlap D' E' J)
 (P:product ar D E W R) (Q:product ar D' E' V R')
 (X:sharing D D') (Y:sharing E E') (Z:sharing I J)
 (w:Wiring.valid S W) (v:Wiring.valid T V) (c:coherent S W) (c':coherent T V)
 (m:same_labels S T W V) (a:pointed S T W V \/ matches S T W V)
 (b:per_variable S T W) : sharing R R'.
Proof.
  pose proof (wf_from_signature s) as ss. pose proof (wf_from_signature t) as tt.
  pose proof (theorem61_sum d e d' e' ss tt i j A B K L X Y Z) as H.
  pose proof (variable_charges ss tt w v c c' m (proj1 H) a b) as F.
  eapply sharing_trans; [apply sharing_sym;exact (product_realization s A w P)|].
  eapply sharing_trans; [exact (Lemma49_sharing s t w v c c' m H a F)|].
  exact (product_realization t B v Q).
Qed.
