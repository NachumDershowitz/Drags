(* Closure of the complete finite test under variants. A given injection
   on variables is extended, on the finite input support, to a permutation.
   Pulling back an entire target test under its inverse also pulls back
   the private alphabet, without any surjectivity requirement on the
   original injection. *)
From Coq Require Import List Arith Bool.
Require Import Sharing Indexed ChurchRosser Interface Frames Tests
 Protocol Monotonicity BoundNames CutPlan Comparisons SmallTests TrialNames
 TrialTransfer Submission.
Require NamedWeakening.
Set Implicit Arguments.

Local Definition transpose (a b x:nat) :=
 if Nat.eq_dec x a then b else if Nat.eq_dec x b then a else x.
Local Lemma undo a b x : transpose a b (transpose a b x)=x.
Proof. unfold transpose;repeat destruct Nat.eq_dec;congruence. Qed.
Local Lemma permute (f:nat->nat) (I:injective f) (l:list nat) :
 exists g r:nat->nat,(forall x,r (g x)=x) /\ (forall x,g (r x)=x) /\
                     (forall x,In x l -> g x=f x).
Proof.
 induction l as [|a l IH].
 - exists (fun x=>x),(fun x=>x). repeat split;intros x H;inversion H.
 - destruct IH as [g [r [U [V W]]]].
   exists (fun x=>transpose (g a) (f a) (g x)),(fun x=>r (transpose (g a) (f a) x)).
   split;[intro x;rewrite undo;auto|]. split;[intro x;rewrite V,undo;auto|].
   intros x X. unfold transpose. destruct (Nat.eq_dec (g x) (g a)) as [K|K].
   + apply (f_equal r) in K. rewrite !U in K. now subst.
   + destruct X as [->|X];[contradiction|].
     destruct (Nat.eq_dec (g x) (f a)) as [R|R];auto.
     rewrite (W _ X) in R. now rewrite (I _ _ R) in K.
Qed.

Local Lemma labelled f D x a :
 label (relab f D) x=inr a <-> exists b,label D x=inr b /\ a=f b.
Proof.
 change (label (relab f D) x) with (letter f (label D x)).
 destruct (label D x) as [i|b];simpl.
 - split;[discriminate|intros [y [T _]];discriminate].
 - split;[intro T;exists b;split;congruence|intros [y [T U]];congruence].
Qed.
Local Lemma occurs_image f D a :
 occurs (relab f D) a <-> exists b,occurs D b /\ a=f b.
Proof.
 split.
 - intros [x [H L]]. apply labelled in L as [b [T U]]. exists b;split;[exists x|];auto.
 - intros [b [[x [H L]] ->]]. exists x;split;[exact H|apply labelled;exists b;auto].
Qed.
Local Lemma positive_image f D a :
 positive (relab f D) a <-> exists b,positive D b /\ a=f b.
Proof.
 split.
 - intros [x [H L]]. apply labelled in L as [b [T U]]. exists b;split;[exists x|];auto.
 - intros [b [[x [H L]] ->]]. exists x;split;[exact H|apply labelled;exists b;auto].
Qed.
Lemma face_variant D E f : face D E -> face (relnamed f D) (relnamed f E).
Proof.
 intros [A [B [C T]]]. split;[exact A|]. split.
 - intro a. cbn [relnamed graph_of]. rewrite !occurs_image. split;intros [b [V W]];
   exists b;split;[apply B| |apply B|];auto.
 - split.
   + intro a. cbn [relnamed graph_of]. rewrite !positive_image. split;intros [b [V W]];
     exists b;split;[apply C| |apply C|];auto.
   + intros x y H a. cbn [relnamed graph_of]. rewrite !labelled.
     split;intros [b [V W]];exists b;split;[apply (T _ _ H)| |apply (T _ _ H)|];auto.
Qed.
Definition pull (f:nat->nat) u :=
 {| sample:=sample u; deleted:=fun a=>deleted u (f a);
    reserve:=reserve u; destination:=fun c a=>destination u c (f a) |}.
Lemma pull_family D q u f (I:injective f) (T:family (relnamed f D) q u) :
 family D q (pull f u).
Proof.
 constructor.
 - intro n. rewrite (position_set T n). unfold survives.
   assert (A:forall x,
     match label (relnamed f D) x with inl _=>True|inr a=>deleted u a=false end =
     match label D x with inl _=>True|inr a=>deleted (pull f u) a=false end).
   { intro x. change (label (relnamed f D) x) with (letter f (label D x)).
     destruct (label D x);reflexivity. }
   split;intros [x [X [Y Z]]];exists x;split;[exact X| |exact X|];split;auto;
   [rewrite <-A|rewrite A];exact Z.
 - exact (distinct_positions T).
 - intros a O B. assert (H:occurs (relnamed f D) (f a)) by (apply occurs_image;exists a;auto).
   destruct (required_deletion T H B) as [x [X Y]].
   exists x;split;[exact X|apply (letter_inv f I);exact Y].
 - exact (permitted T).
 - exact (selected T).
 - intros c a i X Y H Z. exact (@target_live _ _ _ T c (f a) i X Y
    (proj2 (positive_image f D (f a)) (ex_intro _ a (conj H eq_refl))) Z).
 - intros c i X Y. rewrite (cover_test T c i X Y).
   split;intros [S|[a [K [P Q]]]];try (left;exact S);right.
   + apply positive_image in P as [b [P ->]]. exists b;auto.
   + exists (f a). split;[exact K|]. split;[apply positive_image;exists a;auto|exact Q].
 - exact (at_most_one T).
Qed.

Section Inverse.
Variables (D:named) (u:trial) (f:nat->nat) (I:injective f) (r:nat->nat)
          (p':nat->nat->nat) (c:nat).
Let p:=fun c a=>r (p' c (f a)).
Let old:=slice D (pull f u) p c.
Let new:=slice (relnamed f D) u p' c.
Local Lemma active_image a :
 active (relnamed f D) u c a <-> exists b,active D (pull f u) c b /\ a=f b.
Proof.
 split.
 - intros [X [Y Z]]. apply positive_image in Y as [b [P ->]].
   exists b. unfold active. auto.
 - intros [b [[X [Y Z]] ->]]. split;[exact X|]. split;[apply positive_image;exists b;auto|exact Z].
Qed.
Let target (a:address):address :=
 match a with inl n=>inl n | inr b=>inr (f b) end.
Variable G:named.
Local Lemma retained_image x :
 retained old (label G x)=retained new (label (relnamed f G) x).
Proof.
 change (label (relnamed f G) x) with (letter f (label G x)).
 destruct (label G x);easy.
Qed.
Local Lemma valid_image i a :
 valid_address new (relnamed f G) i (target a) -> valid_address old G i a.
Proof.
 destruct a as [n|b].
 - intros [x [X [Y Z]]]. exists x;split;[exact X|]. split;[exact Y|].
   now rewrite retained_image.
 - intro A. apply active_image in A as [w [A B]]. now rewrite (@I _ _ B).
Qed.
Variable k:chart.
Let j:chart:={|copy:=copy k;extra:=fun i a=>extra k i (f a);owner:=owner k|}.
Local Lemma route_image i x :
 route new (relnamed f G) k i x=route old G j i x.
Proof.
 unfold route. change (label (relnamed f G) x) with (letter f (label G x)).
 destruct (label G x) as [z|b];[easy|]. simpl.
 destruct (deleted u (f b)),(destination u c (f b));easy.
Qed.
Local Lemma address_injection a b : target a=target b -> a=b.
Proof.
 destruct a,b;unfold target;try congruence.
 intro T;injection T as T. f_equal;auto.
Qed.
Local Lemma embedded_pull (B:embeds new (relnamed f G) k) : embeds old G j.
Proof.
 intros i l a b [X A] [Y R] T.
 assert (H:i=l /\ target a=target b).
 { apply B.
   - split;[exact X|]. destruct a as [x|z].
     + destruct A as [L K];split;[exact L|]. rewrite <-retained_image;exact K.
     + apply active_image;exists z;auto.
   - split;[exact Y|]. destruct b as [x|z].
     + destruct R as [L K];split;[exact L|]. rewrite <-retained_image;exact K.
     + apply active_image;exists z;auto.
   - destruct a,b;exact T. }
 split;[apply H|apply address_injection,H].
Qed.
Local Lemma register_left n a m (A:register old n=Some (a,m)) : target a=a /\ locate j 0 a=locate k 0 a.
Proof.
 simpl in A. destruct Nat.eq_dec;[|discriminate]. destruct (reserve u c) as [[v w]|];[|discriminate].
 inversion A;auto.
Qed.
Local Lemma draw_pull P (W:renders new (relnamed f G) P k)
 (B:forall a,occurs G a -> r (f a)=a) : renders old G (relnamed r P) j.
Proof.
 constructor.
 - exact (owner_ok W).
 - intros i a X Y Z. apply valid_image.
   assert (R:target (redirect old i a)=redirect new i (f a)).
   { simpl. destruct (destination u c (f a));easy. }
   rewrite R. apply (@used _ _ _ _ W i (f a) X);[apply positive_image;exists a;auto|exact Z].
 - intros i x X Y Z. rewrite retained_image in Z.
   destruct (@inside_data _ _ _ _ W i x X Y Z) as [L [K T]].
   split;[exact L|]. split.
   + change (letter r (label P (copy k i x))=label G x). rewrite K.
     change (letter r (letter f (label G x))=label G x).
     destruct (label G x) as [n|a] eqn:H;[easy|]. simpl.
     rewrite B;[easy|exists x;auto].
   + change (args P (copy k i x)=map (route old G j i) (args G x)).
     rewrite T. apply map_ext;apply route_image.
 - intros i a X Y.
   assert (R:outside new i (f a)) by (apply active_image;exists a;auto).
   destruct (@outside_data _ _ _ _ W i (f a) X R) as [L [K [T _]]].
   split;[exact L|]. split.
   + change (letter r (label P (extra k i (f a)))=inr (p c a)). now rewrite K.
   + split;[exact T|intros w []].
 - intros z Z. destruct (@exhaustive _ _ _ _ W z Z) as [i [X [[x [L [H R]]]|[a [Y R]]]]].
   + exists i;split;auto. left;exists x. rewrite retained_image;auto.
   + apply active_image in Y as [b [U ->]]. exists i;split;auto. right;exists b;auto.
 - intros z Z. destruct (@root_out _ _ _ _ W z Z) as [a [R L]].
   exists a;split;[exact R|]. rewrite (proj2 (@register_left _ _ _ R));auto.
 - intros n a m A.
   destruct (@root_in _ _ _ _ W n a m A) as [R [X [Y Z]]].
   destruct (@register_left _ _ _ A) as [U V].
   split;[apply valid_image;rewrite U;exact R|rewrite V;auto].
Qed.
End Inverse.

Local Lemma pull_drawing (D G:named) u p' c f r (I:injective f)
 (B:forall a,occurs G a -> r (f a)=a) P :
 drawn (slice (relnamed f D) u p' c) (relnamed f G) P ->
 drawn (slice D (pull f u) (fun c a=>r (p' c (f a))) c) G (relnamed r P).
Proof.
 intros [k [X [Y Z]]]. eexists. split.
 - exact (@draw_pull D u f I r p' c G k P X B).
 - split;[exact (@embedded_pull D u f I r p' c G k Y)|exact Z].
Qed.
Local Definition ident_inj : injective (fun x=>x) := fun _ _ E=>E.
Section Transport.
Variables (g r:nat->nat) (V:forall a,g (r a)=a).
Local Lemma roundtrip P :
 indexed (assigned g ident_inj (relnamed r P)) P.
Proof.
 apply rename_index,reindex_rename.
 split;[split;[intro;reflexivity|]|reflexivity].
 intros x X. split;[|split;reflexivity]. change (letter g (letter r (label P x))=label P x).
 destruct (label P x);[easy|]. simpl;now rewrite V.
Qed.
Local Lemma push_forms (A:piece->named) l U :
 forms (fun i=>relnamed r (A i)) l U -> forms A l (assigned g ident_inj U).
Proof.
 intros [W [Y Z]]. split.
 - intros i R.
   eapply NamedWeakening.keep_provides;[exact (named_sym (roundtrip (A i)))|].
   apply assigned_provides,W;auto.
 - split;intros v H.
   + destruct (Y v H) as [i [x [R B]]]. pose proof (roundtrip (A i)) as S.
     destruct (proj1 (proj1 S) x (proj1 (bisim_step B))) as [w F].
     exists i,w. split;auto. exact (bisim_trans (bisim_sym F) (relab_bisim g B)).
   + destruct (Z v H) as [i [x [R B]]]. pose proof (roundtrip (A i)) as S.
     destruct (proj1 (proj1 (proj2 S)) x (proj1 B)) as [w F].
     exists i,w. split;auto. exact (mate_cat (mate_rev F) (assigned_mates g ident_inj B)).
Qed.
Variables (D E:named) (f:nat->nat) (I:injective f)
          (p':nat->nat->nat) (T:private (relnamed f D) (relnamed f E) p').
Let p:=fun c a=>r (p' c (f a)).
Local Lemma pull_private
 (F:forall a,occurs D a \/ occurs E a -> g a=f a) : private D E p.
Proof.
 destruct T as [Y [Z H]]. unfold p.
 split;[intros c a A;apply (Y c (f a)),occurs_image;exists (r (p' c (f a)))|split].
 - split;auto. rewrite <- (F (r (p' c (f a))));[now rewrite V|auto].
 - intros c a A. apply (Z c (f a)),occurs_image;exists (r (p' c (f a))).
   split;auto. rewrite <- (F (r (p' c (f a))));[now rewrite V|auto].
 - intros c a d b K. apply (f_equal g) in K. rewrite !V in K.
   destruct (H _ _ _ _ K) as [A B];auto.
Qed.
Local Lemma pull_mask (U:forall a,r (g a)=a) u l n (N:exact_mask (relnamed f D) u p' l n) :
 exact_mask D (pull f u) p l (fun a=>n (g a)).
Proof.
 intros a. rewrite (N (g a)). split.
 - intros [c [v [C [B L]]]]. apply (@active_image D u f I) in B as [b [B ->]].
   exists c,b. split;auto. split;auto. unfold p. rewrite <-L.
   (* Left inverse is needed for all possible mask arguments. *)
   symmetry;apply U.
 - intros [c [v [C [B ->]]]]. exists c,(f v). split;auto. split.
   + apply (@active_image D u f I). exists v;auto.
   + apply V.
Qed.
End Transport.

Theorem variants_test rules (R:variants rules) : variants (passes_test rules).
Proof.
 intros D E f H I. apply small_iff in H as [F [q [Q W]]].
 apply small_iff. split;[now apply face_variant|exists q;split;[exact Q|]].
 intros u p' A' T K Z P C n N.
 destruct (@permute f I (var_names D++var_names E)) as [g [r [U [V S]]]].
 assert (G:injective g).
 { intros a b B. apply (f_equal r) in B. now rewrite !U in B. }
 assert (B:forall a,occurs D a \/ occurs E a -> g a=f a).
 { intros a X. apply S. now rewrite in_app_iff,!has_name. }
 assert (Y:forall a,occurs D a \/ occurs E a -> r (f a)=a).
 { intros a X. now rewrite <-(B a X). }
 set (p:=fun c a=>r (p' c (f a))).
 set (A:=fun i=>relnamed r (A' i)).
 assert (L:private D E p) by exact (@pull_private g r V D E f I p' P B).
 assert (M:copies D E (pull f u) p A).
 { intros c X. split.
   - refine (@pull_drawing D D u p' c f r I _ _ (proj1 (C _ X))).
     intros a J;apply Y;auto.
   - refine (@pull_drawing D E u p' c f r I _ _ (proj2 (C _ X))).
     intros a J;apply Y;auto. }
 pose proof (@pull_mask g r V D f I p' U u _ n N) as X.
 destruct (W (pull f u) p A (@pull_family _ _ _ f I T) K Z L M _ X)
   as [D' [E' [A0 [A1 Path]]]].
 exists (assigned g ident_inj D'),(assigned g ident_inj E').
 split;[exact (@push_forms g r V A' _ _ A0)|]. split;[exact (@push_forms g r V A' _ _ A1)|].
 refine (@assigned_travel g _ ident_inj G (fun a=>n (g a)) n _ rules R D' E' Path).
 split;[easy|intros a _;exists (r a);apply V].
Qed.

Corollary tested_variants R : variants (test R).
Proof.
 intros D E f H I. apply test_equivalent. apply test_equivalent in H.
 exact (@variants_test _ (@closed_variants R) D E f H I).
Qed.
