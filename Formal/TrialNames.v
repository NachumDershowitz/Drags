(* Simultaneous transport of the comparison along fresh private labels
   and distinct names for the copy fibres. The two alphabets are separate. *)
From Coq Require Import List Arith Lia Bool.
Require Import Sharing Indexed ChurchRosser Interface Frames Tests
 Protocol BoundNames CutPlan Comparisons Hygiene FiniteTests.
Require Fresh.
Import ListNotations.
Set Implicit Arguments.
Definition injective (f:nat->nat) := forall x y,f x=f y -> x=y.

Local Lemma extend (l:list nat) (h:nat->nat)
 (I:forall v w,In v l -> In w l -> h v=h w -> v=w) :
 exists f,injective f /\ forall a,In a l -> f a=h a.
Proof.
 destruct (Fresh.high (map h l)) as [n N].
 assert (S:forall a,In a l -> h a<n) by (intros a X;apply N,in_map;auto).
 exists (fun a=>if in_dec Nat.eq_dec a l then h a else n+a).
 split;[|intros;destruct in_dec;tauto].
 intros x y. destruct (in_dec _ x l) as [X|X],(in_dec _ y l) as [Y|Y];auto.
 - pose proof (S x X);lia.
 - pose proof (S y Y);lia.
 - lia.
Qed.
Lemma total_copies D t u h (C:correspondence D t u h) :
 exists g,injective g /\ correspondence D t u g.
Proof.
 destruct C as [M [I [B K]]].
 destruct (extend _ _ I) as [g [G L]]. exists g;split;auto.
 unfold correspondence. rewrite (map_ext_in _ _ _ L). split;auto. split.
 - intros x y _ _;apply G.
 - split;auto. intros c X. rewrite L;auto.
Qed.
Local Lemma choose (F:nat->nat->Prop) l
 (A:forall x,In x l -> exists y,F x y) :
 exists h,forall x,In x l -> F x (h x).
Proof.
 induction l as [|x l IH];[exists (fun x=>x);intros y []|].
 destruct (A x (or_introl eq_refl)) as [y T].
 destruct (IH (fun a X=>A a (or_intror X))) as [g G].
 exists (fun a=>if Nat.eq_dec a x then y else g a). intros a P.
 destruct (Nat.eq_dec a x) as [->|N];auto. destruct P;[congruence|auto].
Qed.
Local Lemma active_eq (D:named) t u h (C:correspondence D t u h) c a
 (X:In c (universe (sample t))) : active D t c a <-> active D u (h c) a.
Proof.
 destruct C as [_ [_ [A J]]]. destruct (J _ X) as [_ K]. unfold active.
 assert (Z:positive D a -> occurs D a).
 { intros [x [H L]]. exists x;split;auto. exact (incoming_live (well D) _ H). }
 split;intros [R [P T]].
 - rewrite <- (A _ (Z P)),<- (K _ P R). auto.
 - rewrite <- (A _ (Z P)) in R. rewrite (K _ P R). auto.
Qed.
Definition fixed (D E:named) (f:nat->nat) :=
 forall a,occurs D a \/ occurs E a -> f a=a.
Definition realizes D t (p p':nat->nat->nat) (h:nat->nat) (f:nat->nat) :=
 forall c a,In c (universe (sample t)) -> active D t c a -> f (p c a)=p' (h c) a.
Lemma private_assignment (D E:named) t u p p' h
 (C:correspondence D t u h) (P:private D E p) (Q:private D E p') :
 exists f,injective f /\ fixed D E f /\ realizes D t p p' h f.
Proof.
 set (L:=params D t p (universe (sample t))).
 set (K:=var_names D++var_names E).
 pose proof (@parameter_bijection D E t u p p' h C P Q) as [X _].
 assert (J:forall v,In v L -> exists w,parameter_match D t p p' h v w).
 { intros v V. destruct (X v V) as [w [[_ W] _]]. eauto. }
 destruct (choose _ _ J) as [s S].
 assert (Fresh:forall c a,~In (p' c a) K).
 { intros c a. unfold K. rewrite in_app_iff,!has_name.
   destruct Q as [R [T _]]. intros [V|V];[apply (R c a)|apply (T c a)];exact V. }
 assert (Disjoint:forall v,In v L -> ~In v K).
 { intros v V. unfold K. rewrite in_app_iff,!has_name. destruct (S _ V) as (c&a&_&_&->&_).
   destruct P as [R [T _]]. intros [W|W];[apply (R c a)|apply (T c a)];exact W. }
 set (g:=fun a=>if in_dec Nat.eq_dec a L then s a else a).
 assert (Inj:forall x y,In x (L++K) -> In y (L++K) -> g x=g y -> x=y).
 { intros x y. rewrite !in_app_iff. unfold g. intros A B.
   destruct (in_dec _ x L) as [T|T],(in_dec _ y L) as [U|U];auto.
   - destruct (S _ T) as (c&a&Y&_&H&H'),(S _ U) as (d&b&Z&_&I&I').
     rewrite H',I'. intros W. destruct (proj2 (proj2 Q) _ _ _ _ W) as [M ->].
     pose proof (proj1 (proj2 C) _ _ Y Z M). congruence.
   - destruct (S _ T) as (c&a&_&_&_&H). rewrite H. intros W. apply False_ind.
     apply (Fresh (h c) a). rewrite W;tauto.
   - destruct (S _ U) as (c&a&_&_&_&H). rewrite H. intros W. apply False_ind.
     apply (Fresh (h c) a). rewrite <-W;tauto. }
 destruct (extend _ _ Inj) as [f [I R]]. exists f;split;auto. split.
 - intros a O. assert (W:In a K).
   { unfold K. rewrite in_app_iff,!has_name. exact O. }
   rewrite R;[|apply in_or_app;auto]. unfold g. destruct in_dec;auto. now exfalso;apply (Disjoint _ i).
 - intros c a A B. assert (W:In (p c a) L) by (apply params_spec;exists c,a;auto).
   rewrite R;[|apply in_or_app;auto]. unfold g;destruct in_dec;[|contradiction].
   destruct (S _ W) as (d&b&_&_&H&H'). destruct (proj2 (proj2 P) _ _ _ _ H) as [-> ->];auto.
Qed.
Definition maps_mask (f:nat->nat) (m n:nat->bool) :=
 (forall a,n (f a)=m a) /\ (forall b,n b=true -> exists a,f a=b).
Lemma assigned_mask (D:named) t u p p' h f m n
 (C:correspondence D t u h) (I:injective f) (A:realizes D t p p' h f)
 (M:exact_mask D t p (universe (sample t)) m)
 (N:exact_mask D u p' (universe (sample u)) n) : maps_mask f m n.
Proof.
 assert (K:forall b,n b=true -> exists a,f a=b /\ m a=true).
 { intros b B. apply N in B as (d&a&Y&Z&->).
   rewrite <-(proj1 C) in Y. apply in_map_iff in Y as [c [<- X]].
   apply (proj2 (@active_eq _ _ _ _ C c a X)) in Z.
   exists (p c a);split;[apply A;auto|apply M;exists c,a;auto]. }
 split.
 - intros b. apply Wiring.equal_booleans. split.
   + intro B. destruct (K _ B) as [v [V H]]. now rewrite <-(I v b V).
   + intros B. apply M in B as (c&a&X&Z&->). apply N. exists (h c),a;split.
     * rewrite <-(proj1 C);now apply in_map.
     * split;[apply (@active_eq _ _ _ _ C c a X)|apply A];auto.
 - intros b B. destruct (K _ B) as [a [H _]]. eauto.
Qed.
Require ReindexMaps.
Section Assign.
Variable f g:nat->nat.
Variable J:injective g.
Definition assigned (X:named) : named.
Proof.
 refine (@Named (relab f X) (fun x=>g (name X x)) (relab_ok f (well X)) _).
 intros x y R S A. exact (distinct X R S (@J _ _ A)).
Defined.
Lemma assigned_pair D E :
 ReindexMaps.same_pair (relnamed f D) (relnamed f E) (assigned D) (assigned E).
Proof.
 constructor;try reflexivity. intros x y.
 unfold mates. cbn [relnamed assigned name graph_of].
 split;intros [X [Y [N Z]]];split;auto;split;auto;split;auto.
Qed.
Lemma assigned_mates D E x y :
 mates D E x y -> mates (assigned D) (assigned E) x y.
Proof. exact (proj1 (ReindexMaps.same_mates (assigned_pair D E) x y)). Qed.
Variable I:injective f.
Local Lemma image_toll D a : toll (assigned D) (f a)=toll D a.
Proof.
 unfold toll. f_equal. apply filter_ext_in. intros x X.
 change ((if tag_eq (letter f (label D x)) (inr (f a)) then true else false)=
   (if tag_eq (label D x) (inr a) then true else false)).
 destruct tag_eq as [T|T],tag_eq as [U|U];auto.
 - exfalso. apply U. apply (letter_inv f I);exact T.
 - rewrite U in T. exfalso;apply T;reflexivity.
Qed.
Variables m n:nat->bool.
Hypothesis M:maps_mask f m n.
Local Lemma image_free D (K:free m D) : free n (assigned D).
Proof.
 intros x a X. change (letter f (label D x)=inr a -> n a=false).
 destruct (label D x) as [z|z] eqn:T;[discriminate|].
 simpl. intro A. injection A as A. rewrite <-A,(proj1 M). exact (K x z X T).
Qed.
Variable rules:Rel named.
Hypothesis V:variants rules.
Local Lemma image_link D E :
 link rules m D E -> link rules n (assigned D) (assigned E).
Proof.
 intros [H|[R T]].
 - left;exact (ReindexMaps.pair_index (assigned_pair D E) (relab_index f H)).
 - right;split.
   + destruct (@relab_raw rules V f I D E R) as [L [K [S B]]].
     exists L,K;split;auto. exact (ReindexMaps.pair_products (assigned_pair D E) B).
   + intros a A. destruct (proj2 M _ A) as [b <-]. rewrite !image_toll. apply T. now rewrite <-(proj1 M).
Qed.
Theorem assigned_travel D E :
 travel rules m D E -> travel rules n (assigned D) (assigned E).
Proof.
 intros [K [L T]]. split;[apply image_free;auto|split;[apply image_free;auto|]].
 clear K L. induction T;[constructor|].
 eapply go;[|exact IHT]. destruct H as [[A [B C]]|[A [B C]]];[left|right].
 all: split;[apply image_free|split;[apply image_free|apply image_link]];auto.
Qed.
End Assign.
