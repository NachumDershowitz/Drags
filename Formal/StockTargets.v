(* Section 8. Selecting copies by their actual heads in a disjoint forest. *)
From Coq Require Import Arith List Sorting.Permutation.
Require Import Terms TermsForward.
Import TermDrag NamedTrees ListNotations.
Set Implicit Arguments.

Lemma heads_view A ts h v y :
 views A (kids ts) h v -> In y h ->
 exists t l, In t ts /\ view A t y l /\ incl l v.
Proof.
 revert h v. induction ts as [|t ts IH];intros h v T I.
 - inversion T;subst. contradiction.
 - inversion T as [|t' i l f' h' k U V];subst.
   destruct I as [<-|J].
   + exists t,l. split;[now left|]. split;[exact U|].
     intros x X. apply in_app_iff;auto.
   + destruct (IH _ _ V J) as (s&m&S&W&L).
     exists s,m. split;[now right|]. split;[exact W|].
     intros x X. apply in_app_iff;auto.
Qed.

Lemma cat_views A f g i j l m :
 views A f i l -> views A g j m -> views A (cat f g) (i++j) (l++m).
Proof.
 intros F G. induction F; simpl;[exact G|].
 rewrite <- app_assoc. constructor;auto.
Qed.

(* The unused terms are read from a list of actual components in the
   same cells. Their heads are exactly the stock heads having no incoming
   wire, including when some or all of the term values coincide. *)
Definition omitted (A:cells) (w:W.Board) (ts:list tree) h v us :=
 views A (kids ts) h v /\ NoDup v /\
 exists spare u, views A (kids us) spare u /\ incl u v /\ NoDup u /\
   (forall y, In y spare <-> In y h /\ ~exists x,w x=Some y).

Lemma omitted_intro A (w:W.Board) ts h v used targets m us spare u :
 views A (kids ts) h v -> NoDup v ->
 views A (kids used) targets m -> views A (kids us) spare u ->
 Permutation (targets++spare) h -> Permutation (m++u) v ->
 (forall y, In y h -> ((exists x, w x=Some y) <-> In y targets)) ->
 omitted A w ts h v us.
Proof.
 intros S N U R T V J. split;[exact S|]. split;[exact N|].
 exists spare,u. split;[exact R|].
 split.
 - intros x X. apply (Permutation_in x V). apply in_app_iff;auto.
 - pose proof (Permutation_NoDup (Permutation_sym V) N) as D.
   apply nd_parts in D as [M [L Z]].
   split;[exact L|]. intro y. split.
   + intro Y. assert (I:In y h) by (apply (Permutation_in y T),in_app_iff;auto).
     split;[exact I|]. intros E.
     exact (Z y (hsubset U y (proj1 (J y I) E)) (hsubset R y Y)).
   + intros [I H]. pose proof (Permutation_in y (Permutation_sym T) I) as B.
     apply in_app_iff in B. destruct B as [Y|Y];[|exact Y].
     exfalso. apply H. now apply (proj2 (J y I)).
Qed.
