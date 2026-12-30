(* Equal catalogue entries compare the same two sums up to indexed
   sharing and the two independent renamings. *)
From Coq Require Import List Arith Lia Bool.
Require Import Sharing Indexed ChurchRosser Interface Frames Tests
 Protocol BoundNames CutPlan Comparisons Hygiene FiniteTests TrialNames.
Import ListNotations.
Set Implicit Arguments.
Section Draw.
Variables (D G:named) (t u:trial) (p p':nat->nat->nat) (g f:nat->nat).
Hypotheses (C:correspondence D t u g) (J:injective g) (P:realizes D t p p' g f)
 (B:forall a,occurs G a -> occurs D a)
 (Y:forall a,positive G a -> positive D a)
 (F:forall a,occurs G a -> f a=a).
Variable c:nat.
Hypothesis X:In c (universe (sample t)).
Let old:=slice D t p c.
Let new:=slice D u p' (g c).
Local Lemma keep_same x (L:live G x) :
 retained old (label G x)=retained new (label G x).
Proof.
 unfold retained. destruct (label G x) as [i|a] eqn:M;[easy|]. simpl.
 rewrite (proj1 (proj2 (proj2 C)) a);[easy|apply B;exists x;auto].
Qed.
Local Lemma letter_same x (L:live G x) :
 letter f (label G x)=label G x.
Proof.
 destruct (label G x) as [i|a] eqn:M;[easy|]. simpl.
 rewrite (@F a);[easy|exists x;auto].
Qed.
Local Lemma route_same k i z (H:incoming G z) :
 route old G k i z=route new G k i z.
Proof.
 unfold route. destruct (label G z) as [i'|a] eqn:L;[easy|].
 assert (Q:positive D a) by (apply Y;exists z;auto).
 assert (M:occurs D a) by (apply B;exists z;split;[exact (incoming_live (well G) z H)|auto]).
 simpl. rewrite <-(proj1 (proj2 (proj2 C)) a M).
 destruct (deleted t a) eqn:R;[|easy]. rewrite (proj2 (proj2 (proj2 (proj2 C)) _ X) _ Q R);easy.
Qed.
Local Lemma register_same n :
 register new (g n)=register old n.
Proof.
 simpl. rewrite (proj1 (proj2 (proj2 (proj2 C)) _ X)).
 destruct (Nat.eq_dec (g n) (g c)),(Nat.eq_dec n c);auto;[exfalso;apply n0,J;auto|congruence].
Qed.
Local Lemma active_same a : active D t c a <-> active D u (g c) a.
Proof. exact (@TrialNames.active_eq _ _ _ _ C c a X). Qed.
Lemma slice_agrees U V (W:drawn old G U) (T:drawn new G V) :
 indexed (assigned f J U) V.
Proof.
 destruct W as [k [A _]],T as [d [H _]].
 refine (@frames_preserve new G G _ _ k d _ H (named_refl G)).
 constructor.
 - exact (owner_ok A).
 - exact (used H).
 - intros i x I L K. rewrite <- (@keep_same _ L) in K.
   destruct (@inside_data _ _ _ _ A i x I L K) as [M [N O]].
   split;[exact M|]. split.
   + change (letter f (label U (copy k i x))=label G x).
     rewrite N. exact (@letter_same _ L).
   + change (args U (copy k i x)=map (route new G k i) (args G x)).
     rewrite O. apply map_ext_in. intros z Z.
     apply route_same,in_flat_map. exists x;auto.
 - intros i a I K. pose proof (proj2 (active_same a) K) as A0.
   destruct (@outside_data _ _ _ _ A i a I A0) as [M [N [O _]]]. split;[exact M|]. split.
   + change (letter f (label U (extra k i a))=inr (p' (g c) a)).
     rewrite N. simpl. rewrite (@P c a X A0). easy.
   + split;[exact O|intros w []].
 - intros z Z. destruct (@exhaustive _ _ _ _ A z Z) as [i [I [[x [M [N L]]]|[a [B0 L]]]]].
   + exists i;split;auto. left;exists x;rewrite <-(@keep_same _ M);auto.
   + exists i;split;auto. right;exists a. split;auto. apply active_same;exact B0.
 - intros z Z. destruct (@root_out _ _ _ _ A z Z) as [a [R M]]. exists a;split;auto.
   change (register new (g (name U z))=Some (a,roots U z)). now rewrite register_same.
 - intros n a b K.
   assert (M:n=g c).
   { simpl in K;destruct Nat.eq_dec;[auto|discriminate]. }
   subst n. pose proof (proj1 (@root_in _ _ _ _ H _ _ _ K)) as R.
   rewrite register_same in K.
   destruct (@root_in _ _ _ _ A _ _ _ K) as [_ [L [O Z]]].
   split;[exact R|]. split;[exact L|]. split;[|exact Z].
   change (g (name U (locate k 0 a))=g c). now rewrite O.
Qed.
End Draw.
Require NamedWeakening.
Section Rows.
Variables (D E:named) (t u:trial) (p p':nat->nat->nat) (A A':piece->named)
 (g f:nat->nat).
Hypotheses (C:correspondence D t u g) (J:injective g) (P:realizes D t p p' g f)
 (X:fixed D E f) (H:face D E) (M:copies D E t p A) (N:copies D E u p' A').
Let L:=universe (sample t).
Let K:=universe (sample u).
Lemma row_index c b (Y:In c L) :
 indexed (assigned f J (A (c,b))) (A' (g c,b)).
Proof.
 assert (Z:In (g c) K) by (unfold K;rewrite <-(proj1 C);now apply in_map).
 destruct b.
 - refine (@slice_agrees D E t u p p' g f C J P _ _ _ c Y _ _
    (proj2 (M c Y)) (proj2 (N _ Z))).
   + intros a;apply (proj2 (proj1 (proj2 H) a)).
   + intros a;apply (proj2 (proj1 (proj2 (proj2 H)) a)).
   + intros a B;apply X;auto.
 - refine (@slice_agrees D D t u p p' g f C J P _ _ _ c Y _ _
    (proj1 (M c Y)) (proj1 (N _ Z)));auto.
Qed.

Lemma assigned_provides G U : provides G U -> provides (assigned f J G) (assigned f J U).
Proof.
 intros [F B]. split.
 - intros x T. destruct (F x T) as [y Y]. exists y;exact (relab_bisim f Y).
 - intros x T. destruct (B x T) as [y [W Y]]. exists y;split.
   + exact (assigned_mates f J W).
   + exact (relab_bisim f Y).
Qed.
Lemma assigned_forms b U : forms A (side b L) U -> forms A' (side b K) (assigned f J U).
Proof.
 intros [W [Y Z]]. split.
 - intros r R. apply in_map_iff in R as [d [<- R]]. unfold K in R.
   rewrite <-(proj1 C) in R. apply in_map_iff in R as [c [<- T]].
   eapply NamedWeakening.keep_provides;[exact (named_sym (row_index c b T))|].
   apply assigned_provides,W. now apply (in_map (fun i:nat=>(i,b))).
 - split;intros v V.
   + destruct (Y v V) as [r [x [R B]]]. apply in_map_iff in R as [c [<- T]].
     pose proof (row_index c b T) as S.
     destruct (proj1 (proj1 S) x (proj1 (bisim_step B))) as [w F].
     exists (g c,b),w. split;[apply (in_map (fun i:nat=>(i,b)));unfold K;rewrite <-(proj1 C);now apply in_map|].
     exact (bisim_trans (bisim_sym F) (relab_bisim f B)).
   + destruct (Z v V) as [r [x [R B]]]. apply in_map_iff in R as [c [<- T]].
     pose proof (row_index c b T) as S.
     destruct (proj1 (proj1 (proj2 S)) x (proj1 B)) as [w F].
     exists (g c,b),w. split;[apply (in_map (fun i:nat=>(i,b)));unfold K;rewrite <-(proj1 C);now apply in_map|].
     exact (mate_cat (mate_rev F) (assigned_mates f J B)).
Qed.
End Rows.
Theorem transfer_comparison rules (V:variants rules) D E (H:face D E)
 q t p A r u p' A'
 (T:NoDup (universe (sample t))) (U:NoDup (universe (sample u)))
 (X:private D E p) (Y:private D E p')
 (M:copies D E t p A) (N:copies D E u p' A')
 (Z:describe_test D q t=describe_test D r u) :
 comparison rules D t p A (universe (sample t)) ->
 comparison rules D u p' A' (universe (sample u)).
Proof.
 destruct (@copy_correspondence D q t r u T U Z) as [h L].
 destruct (@total_copies D t u h L) as [g [J C]].
 destruct (@private_assignment D E t u p p' g C X Y) as [f [I [B P]]].
 intros Test n Mask. destruct (make_mask D t p (universe (sample t))) as [m Old].
 destruct (Test m Old) as [W [W' [F [F' Path]]]].
 pose proof (@assigned_mask D t u p p' g f m n C I P Old Mask) as New.
 exists (assigned f J W),(assigned f J W').
 split;[exact (@assigned_forms D E t u p p' A A' g f C J P B H M N false W F)|].
 split;[exact (@assigned_forms D E t u p p' A A' g f C J P B H M N true W' F')|].
 exact (@assigned_travel f g J I m n New rules V W W' Path).
Qed.

Theorem comparison_iff rules (V:variants rules) D E (H:face D E)
 q t p A r u p' A'
 (T:NoDup (universe (sample t))) (U:NoDup (universe (sample u)))
 (X:private D E p) (Y:private D E p')
 (M:copies D E t p A) (N:copies D E u p' A')
 (Z:describe_test D q t=describe_test D r u) :
 comparison rules D t p A (universe (sample t)) <->
 comparison rules D u p' A' (universe (sample u)).
Proof.
 split.
 - exact (@transfer_comparison rules V D E H q t p A r u p' A' T U X Y M N Z).
 - exact (@transfer_comparison rules V D E H r u p' A' q t p A U T Y X N M (eq_sym Z)).
Qed.
