(* Section 7, products of drags with roots numbered by occurrence.
   The context may vary its initial root valences as in restoration.
   Only the endpoint pairing and inherited residual pairs enter this
   statement. The numerical block bounds are not needed for this law. *)
From Coq Require Import List Arith Bool Permutation.
Require Import Sharing Indexed Valences OccurrencePairing.
Set Implicit Arguments.

Definition match_targets (xs ys:list nat) (u v:option nat) : Prop :=
 match u,v with
 | None,None=>True
 | Some x,Some y=>paired_at xs ys x y
 | _,_=>False end.

Definition bindings (D E C:graph) (W V:board) :=
 forall x y a, live D x -> live E y -> label D x=inr a ->
       label E y=inr a -> extends_choice C (W x) (V y).

Definition attaches (C:graph) xs ys (W V:board) :=
 forall z, live C z -> match_targets xs ys (W z) (V z).

Definition corresponding D E C xs ys W V :=
 bindings D E C W V /\ attaches C xs ys W V.

Definition retained (C:graph) xs ys ps qs :=
 forall x y, paired_at ps qs x y ->
                paired_at xs ys x y \/ (live C x /\ x=y).

Section OccurrenceProducts.
Context {D E C K G H:graph} {W V:board} {xs ys:list nat}.
Hypotheses (d:graph_ok D) (e:graph_ok E)
 (A:indexed_sharing D E xs ys) (T:same_body C K) (O:graph_ok C) (Z:graph_ok K)
 (L:board_ok D C G W) (R:board_ok E K H V)
 (B:corresponding D E C xs ys W V).
Let s:=proj1 L.
Let t:=proj1 R.
Lemma left_bisim x y (J:bisim D E x y) : bisim G H x y.
Proof.
 destruct (bisim_step J) as [X [Y _]].
 exact (bisim_trans (bisim_sym (copied_left d s _ X))
        (bisim_trans J (copied_left e t _ Y))).
Qed.
Lemma right_bisim x y (J:bisim C C x y) : bisim G H x y.
Proof.
 destruct (bisim_step J) as [X [Y _]].
 exact (bisim_trans (bisim_sym (copied_right O s _ X))
        (bisim_trans J (bisim_trans (body_bisim T O _ Y)
           (copied_right Z t _ (proj1 (proj1 T _) Y))))).
Qed.
Lemma track x y : paired_at xs ys x y \/ (live C x /\ x=y) -> bisim G H x y.
Proof.
 intros [U|[U <-]].
 - apply left_bisim;exact (paired_point (proj2 (proj2 A)) U).
 - apply right_bisim;exact (bisim_refl O _ U).
Qed.
Lemma body_values : equal_values G H.
Proof.
 split;intros x X.
 - destruct (part_cases s x X) as [I|I].
   + destruct (proj1 (proj1 A) x I) as [y Y]. exists y;apply left_bisim;auto.
   + exists x;apply track;auto.
 - destruct (part_cases t x X) as [I|I].
   + destruct (proj2 (proj1 A) x I) as [y Y]. exists y;apply left_bisim;auto.
   + exists x;apply track;right;split;[apply (proj1 T)|];auto.
Qed.
Lemma binds x y a (X:live D x) (Y:live E y)
 (F:label D x=inr a) (I:label E y=inr a) :
 match W x,V y with
 | None,None=>True
 | Some u,Some v=>bisim G H u v
 | _,_=>False end.
Proof.
 pose proof (proj1 B x y a X Y F I) as U.
 destruct (W x),(V y);try exact U;apply right_bisim;auto.
Qed.
Lemma context_data x (X:live C x) :
 live G x /\ live H x /\ label G x=label H x.
Proof.
 destruct (part_right s x X) as [U I],(part_right t x (proj1 (proj1 T _) X)) as [J F].
 destruct (proj2 T x X). split;auto. split;congruence.
Qed.
Lemma input_data x y (I:bisim D E x y) :
 live G x /\ live H y /\ label G x=label H y /\
 forall a,label G x=inr a ->
 match W x,V y with
 | None,None=>True
 | Some u,Some v=>bisim G H u v
 | _,_=>False end.
Proof.
 destruct (bisim_step I) as [X [Y [U _]]].
 destruct (part_left s _ X),(part_left t _ Y).
 split;auto. split;auto. split;[congruence|].
 intros a E1. apply (@binds x y a X Y);congruence.
Qed.
Lemma forwards : matches G H W V.
Proof.
 intros x u X J. destruct (part_cases s x X) as [I|I].
 - destruct (proj1 (proj1 A) x I) as [y Y].
   destruct (input_data Y) as [_ [F [N P1]]].
   destruct (Wiring.typed (proj1 (proj1 (proj2 (proj2 L)))) x J) as [_ [[k U] _]].
   specialize (P1 k U). rewrite J in P1.
   destruct (V y) as [v|] eqn:H1;[|contradiction]. exists y,v;auto.
 - destruct (context_data x I) as [_ [F N]]. pose proof (proj2 B x I) as D1.
   rewrite J in D1. destruct (V x) as [v|] eqn:E1; [|contradiction].
   exists x,v. split;auto. split;auto. split;auto. apply track;left;exact D1.
Qed.
Lemma backwards : matches H G V W.
Proof.
 intros y v Y J. destruct (part_cases t y Y) as [I|I].
 - destruct (proj2 (proj1 A) y I) as [x X].
   destruct (input_data X) as [F [_ [N P1]]].
   destruct (Wiring.typed (proj1 (proj1 (proj2 (proj2 R)))) y J) as [_ [[k U] _]].
   specialize (P1 k (eq_trans N U)). rewrite J in P1.
   destruct (W x) as [u|] eqn:H1;[|contradiction]. exists x,u. split;auto. split;auto.
   split;auto. now apply bisim_sym.
 - apply (proj1 T) in I. destruct (context_data y I) as [F [_ N]].
   pose proof (proj2 B y I) as D1.
   rewrite J in D1. destruct (W y) as [u|] eqn:E1;[|contradiction].
   exists y,u. split;auto. split;auto. split;auto. apply bisim_sym,track;left;exact D1.
Qed.
Theorem occurrence_products ps qs
 (N:pairing (output G W) (output H V) ps qs)
 (I:retained C xs ys ps qs) :
 indexed_sharing (output G W) (output H V) ps qs.
Proof.
 assert (S:same_labels G H W V).
 { intro a;split;[apply (sends_bound forwards)|apply (sends_bound backwards)]. }
 destruct (proj2 L) as [OG [J [F _]]],(proj2 R) as [OH [U [F' _]]].
 destruct (Lemma49_values OG OH J U F F' S body_values (or_intror forwards)) as [K1 K2].
 split;[exact K2|]. split;[exact N|]. destruct N as [P [Q E1]].
 apply listed_pairs;auto.
 intros x y M1. pose proof (K1 x y (track (I _ _ M1))) as K3.
 pose proof (paired_live P M1) as x1.
 pose proof (paired_live Q (paired_reverse M1)) as y1.
 apply output_live in x1,y1.
 now rewrite (resolve_id G W x (proj2 x1)),(resolve_id H V y (proj2 y1)) in K3.
Qed.
End OccurrenceProducts.

Corollary common_context D E C G H W V xs ys ps qs
 (d:graph_ok D) (e:graph_ok E) (O:graph_ok C)
 (A:indexed_sharing D E xs ys)
 (L:board_ok D C G W) (R:board_ok E C H V)
 (B:corresponding D E C xs ys W V)
 (N:pairing (output G W) (output H V) ps qs)
 (I:retained C xs ys ps qs) :
 indexed_sharing (output G W) (output H V) ps qs.
Proof.
 assert (T:same_body C C) by (split;intros;auto;tauto).
 exact (occurrence_products d e A T O O L R B N I).
Qed.
