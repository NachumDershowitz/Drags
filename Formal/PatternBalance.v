(* Balance of a root-generated rule is inherited by every variant. *)
From Coq Require Import List Arith Lia Bool.
Require Import Sharing Indexed RootMaps Interface Reconstruction Protocol
 BoundNames Balance Submission.
Set Implicit Arguments.
Definition from_roots G := forall x,live G x -> reached G (support G) x.
Lemma reached_live (D:named) x (K:reached D (support D) x) : live D x.
Proof.
 induction K.
 - exact (proj1 (proj1 (support_ok D x) H)).
 - exact (closed_args (well D) _ _ IHK H).
Qed.
Lemma visible_pattern (D:named) (A:from_roots D) : visible D.
Proof.
 intros a [x [X L]]. destruct (A x X) as [x I|u x U I].
 - right;exists x;split;auto. now apply support_ok.
 - left;exists x;split;auto. apply in_flat_map. exists u;split;auto.
   exact (reached_live D U).
Qed.
Lemma visible_relab f G (V:visible G) : visible (relab f G).
Proof.
 intros a [x [X L]]. change (letter f (label G x)=inr a) in L.
 destruct (label G x) as [|b] eqn:B;[discriminate|].
 simpl in L. inversion L;subst.
 destruct (V b (ex_intro _ x (conj X B))) as [[y [Y H]]|[y [Y H]]];
 [left|right];exists y;split;auto;change (letter f (label G y)=inr (f b));now rewrite H.
Qed.
Lemma toll_image f G a (I:forall a b,f a=f b -> a=b) : toll (relab f G) (f a)=toll G a.
Proof.
 unfold toll. f_equal. apply filter_ext_in;intros x X.
 change ((if tag_eq (letter f (label G x)) (inr (f a)) then true else false)=
    (if tag_eq (label G x) (inr a) then true else false)).
 destruct tag_eq,tag_eq;auto.
 - f_equal. assert (T:label G x=inr a) by (eapply letter_inv;[exact I|exact e]).
   contradiction.
 - rewrite e in n;contradiction n;reflexivity.
Qed.
Lemma toll_origin f G a (H:0<toll (relab f G) a) : exists b,a=f b.
Proof.
 apply toll_pos in H. destruct H as [x [_ Y]]. change (letter f (label G x)=inr a) in Y.
 destruct (label G x) as [n|b];[discriminate|exists b;now inversion Y].
Qed.
Lemma balanced_variant f (D E:named) (I:forall a b,f a=f b -> a=b) (B:balanced D E) :
 balanced (relnamed f D) (relnamed f E).
Proof.
 destruct B as [A [R T]]. split;[exact A|]. split.
 - intros x y M a. specialize (R _ _ M).
   change (letter f (label D x)=inr a <-> letter f (label E y)=inr a).
   destruct (label D x) as [n|n],(label E y) as [k|k];simpl;[intuition discriminate|specialize (R k)|specialize (R n)|specialize (R n)];
     intuition congruence.
 - intros a. change (toll (relab f D) a=toll (relab f E) a).
   destruct (Nat.eq_dec (toll (relab f D) a) 0),
     (Nat.eq_dec (toll (relab f E) a) 0);try lia.
   all: match goal with H:toll (relab ?ff ?G) ?a0<>0 |- _ =>
       destruct (@toll_origin ff G a0 ltac:(lia)) as [b ->] end;
       rewrite !toll_image;auto.
Qed.
Definition balanced_patterns (R:assertions) :=
 forall D E,named_basis R D E -> from_roots D /\ from_roots E /\ balanced D E.
Theorem instances_balanced R (B:balanced_patterns R) :
 forall D E,instances R D E -> visible D /\ visible E /\ balanced D E.
Proof.
 induction 1.
 - destruct (B _ _ H) as [X [Y A]]. split;[exact (visible_pattern D X)|].
   split;[exact (visible_pattern E Y)|auto].
 - destruct IHinstances as [X [Y A]]. split;[exact (@visible_relab f _ X)|].
   split;[exact (@visible_relab f _ Y)|now apply balanced_variant].
Qed.

Require Import ChurchRosser BalancedLift BalancedBoard BalancedPrepare Monotonicity ContextStage.
Theorem transport_derivation R (M:balanced_patterns R) u D E
 (A:path (direct (instances R) u) D E) K G W X
 (C:graph_ok K) (P:board_ok D K G W) (J:same_targets D W)
 (O:graph_of X=output G W) :
 exists X' Y K' G' H W' V,
    prepared D K K' W W' /\ renaming X X' /\
    extension D E X' Y K' G' H W' V (RootMaps.transport D E) /\
    uniform_pair D E W' V /\ path (direct (instances R) u) X' Y.
Proof.
 exact (@balanced_lift (instances R) (@closed_variants R) (@instances_balanced R M)
    u D E A K G W X C P J O).
Qed.
