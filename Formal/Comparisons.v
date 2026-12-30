(* Definition 88 and the finite test, on actual named sums. *)
From Coq Require Import List Arith Bool Lia Arith.Cantor.
Require Import Sharing Indexed ChurchRosser Interface Frames Draw Tests Covers
 Layout BoundNames Protocol CutPlan.
Require Fresh.
Import ListNotations.
Set Implicit Arguments.
Definition private (D E:named) (p:nat->nat->nat) :=
 (forall c a,~occurs D (p c a)) /\ (forall c a,~occurs E (p c a)) /\
 forall c a b v,p c a=p b v -> c=b /\ a=v.
Definition copies (D E:named) t p (A:piece->named) :=
 forall c,In c (universe (sample t)) ->
 drawn (slice D t p c) D (A (c,false)) /\ drawn (slice D t p c) E (A (c,true)).
Definition comparison rules D t p A l :=
 forall m,exact_mask D t p l m ->
 exists X Y,forms A (side false l) X /\ forms A (side true l) Y /\ travel rules m X Y.
Definition comparisons rules (D:named) q t p A :=
 let e:=sample t in
 match pos e with
 | []=>forall c,In c (universe e) -> comparison rules D t p A [c]
 | i::r=>forall l,incl l (universe e) -> NoDup l ->
    (forall c,In c l -> regular D q t c) ->
    minimal (i::r) (hits e) l -> length l<=length (i::r) ->
    comparison rules D t p A l /\
    forall c,In c (universe e) -> ~In c l ->
    comparison rules D t p A (c::l)
 end.
Definition passes_test rules D E :=
 face D E /\ exists q,groups D q /\ forall t p A,
    family D q t -> NoDup (universe (sample t)) ->
    private D E p -> copies D E t p A -> comparisons rules D q t p A.
Definition presentation (rules eqns:Rel named) :=
 forall D E, eqns D E -> passes_test rules D E \/
 convert (named_steps (fun x y=>rules x y /\ passes_test rules x y)) D E.

Definition params D t (p:nat->nat->nat) U :=
 flat_map (fun c=>flat_map (fun x=>
 match label D x with
 | inl _=>[]
 | inr a=>if deleted t a then match destination t c a with None=>[p c a]|_=>[] end else []
 end) (Wiring.heads D)) U.
Lemma params_spec D t p U v : In v (params D t p U) <->
 exists c a,In c U /\ active D t c a /\ v=p c a.
Proof.
 unfold params;rewrite in_flat_map. split.
 - intros [c [C I]]. apply in_flat_map in I. destruct I as [x [X K]].
   destruct (label D x) as [i|a] eqn:L;[contradiction|].
   destruct (deleted t a) eqn:H;[|contradiction]. destruct (destination t c a) eqn:R;[contradiction|].
   destruct K as [<-|[]]. exists c,a. unfold active,positive,incoming. eauto 8.
 - intros [c [a [C [[H [[x [X L]] R]] ->]]]].
   exists c;split;auto. apply in_flat_map. exists x;split;auto. rewrite L,H,R. simpl;auto.
Qed.
Lemma make_mask D t p U : exists m,exact_mask D t p U m.
Proof.
 exists (fun v=>if in_dec Nat.eq_dec v (params D t p U) then true else false).
 intros v. rewrite <-params_spec. destruct in_dec;intuition discriminate.
Qed.
Lemma fresh_alphabet (D E:named) (zs:list nat) :
 exists p d,private D E p /\ (forall c a,d (p c a)=(c,a)) /\ (forall c a,~In (p c a) zs).
Proof.
 destruct (Fresh.high (var_names D++var_names E++zs)) as [n N].
 exists (fun c a=>n+to_nat (c,a)),(fun v=>of_nat (v-n)).
 assert (Z:forall c a,~In (n+to_nat (c,a)) (var_names D++var_names E++zs))
 by (intros c a I;specialize (N _ I);lia).
 split.
 - split;[intros c a I;apply (Z c a),in_or_app;left;now apply has_name|]. split.
   + intros c a I. apply (Z c a),in_or_app;right. apply in_or_app;left;now apply has_name.
   + intros c a b v H. apply Nat.add_cancel_l in H. apply (f_equal of_nat) in H.
     rewrite !cancel_of_to in H. now inversion H.
 - split;intros c a.
   + rewrite Nat.add_comm,Nat.add_sub;apply cancel_of_to.
   + intros I;apply (Z c a),in_or_app;right;apply in_or_app;auto.
Qed.
