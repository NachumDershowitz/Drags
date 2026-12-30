(* The cut groups, residual fibres, and rootless witnesses in the
   completeness proof. No assumption that an eligible cover exists. *)
From Coq Require Import List Arith Lia.
Require Import Sharing Indexed Interface Frames ChurchRosser Covers Tests.
Set Implicit Arguments.
Section Cut.
Context {D:named} {f:plan} {q:nat->nat} {t:trial}.
Let e:=sample t.
Hypotheses (F:family D q t) (Q:groups D q) (S:supported f D).
(* The only extra deletions are at labels absent from rooted positions. *)
Hypothesis keep_positions : forall x,rooted D x ->
 (retained f (label D x)=true <->
   match label D x with inl _=>True | inr a=>deleted t a=false end).
Hypothesis keep_deletions : forall a,remove_label f a=true -> deleted t a=true.
Hypothesis eligible_copies : forall c,In c (universe e) -> regular D q t c -> In c (eligible e).
Hypothesis residual_copies : forall n i k, register f n=Some (inl i,k) ->
 exists c,In c (universe e) /\ reserve t c=Some (i,k).
Hypothesis group_copies : forall j z i, j<count f -> outside f j z ->
 In (inl i) (successors f j z) ->
 exists c,In c (universe e) /\ reserve t c=Some (i,q i).
Hypothesis rootless : forall j,j<count f ->
 exists c, In c (universe e) /\ reserve t c=None /\
 forall a i,remove_label f a=true -> positive D a -> redirect f j a=inl i ->
 destination t c a=Some i.
Theorem eligible_cover : covers (pos e) (hits e) (eligible e).
Proof.
 intros i I. destruct (proj1 (position_set F i) I) as [x [X [N R]]].
 destruct (@S x X (proj2 (@keep_positions x X) R)) as [[n B]|[j [J [[z [Z B]]|[a [A [Y B]]]]]]].
 - rewrite N in B. destruct (@residual_copies n i _ B) as [c [C K]].
   exists c. split.
   + apply eligible_copies;auto. unfold regular. rewrite K. right;exists x;auto.
   + apply (cover_test F c i C I). left;exists (roots D x);auto.
 - rewrite N in B. destruct (@group_copies j z i J Z B) as [c [C K]].
   exists c. split.
   + apply eligible_copies;auto. unfold regular. rewrite K;auto.
   + apply (cover_test F c i C I). left;exists (q i);auto.
 - rewrite N in B. destruct (@rootless j J) as [c [C [K H]]].
   exists c. split.
   + apply eligible_copies;auto. unfold regular. rewrite K;auto.
   + apply (cover_test F c i C I). right. exists a;auto.
Qed.
Theorem trial_usable : stable (universe e) (change e) ->
 NoDup (universe e) -> incl (eligible e) (universe e) -> NoDup (eligible e) -> usable e.
Proof. intros;unfold usable;repeat split;auto using eligible_cover;apply H. Qed.
Theorem positive_grouping :
 exists M,0<M /\ forall i,In i (pos e) -> exists k,0<k /\ M=k*q i.
Proof.
 apply cut_groups. intros i I. destruct (proj1 (position_set F i) I) as [x [X [<- _]]].
 exact (proj1 (@Q x X)).
Qed.
End Cut.

(* A large reservation when q=1 can come only from the unique
   remaining fibre, since all group copies retain one root. *)
Lemma no_duplicate_large t q (residual:nat->nat)
 (source:forall i c k,In c (universe (sample t)) -> reserve t c=Some (i,k) ->
                        k=q i \/ c=residual i) :
 unit_limit t q (universe (sample t)).
Proof.
 intros i c d k j C B Q K J X Y.
 destruct (source _ _ _ C K), (source _ _ _ B J);congruence || lia.
Qed.
