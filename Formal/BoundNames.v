(* Alpha-conversion of the labels bound in one pair of extensions.
   The permutation used below is an involution of finite support. *)
From Coq Require Import List Arith Bool Lia.
Require Import Wiring Sharing Sums Indexed FiniteStages Monotonicity.
Require Fresh.
Set Implicit Arguments.

Definition letter (f:nat->nat) (a:nat+nat) : nat+nat :=
 match a with inl i => inl i | inr i => inr (f i) end.
Definition relab f G := Graph (verts G) (fun x => letter f (label G x)) (args G) (roots G).
Lemma letter_inv f (I:forall a b,f a=f b->a=b) x y :
 letter f x=letter f y -> x=y.
Proof.
 destruct x,y;simpl;try congruence. intro H. injection H as E. f_equal;auto.
Qed.
Lemma relab_ok f G (g:graph_ok G) : graph_ok (relab f G).
Proof.
 constructor;[apply (once g)|apply (closed_args g)|].
 intros x a X. change (letter f (label G x)=inr a -> args G x=nil).
 destruct (label G x) eqn:L;simpl;try discriminate. intros;exact (leaf g _ X L).
Qed.
Definition relnamed f (D:named) :=
 @Named (relab f D) (name D) (relab_ok f (well D)) (distinct D).
Definition variants (rules:named->named->Prop) :=
 forall L R f, rules L R -> (forall a b,f a=f b->a=b) -> rules (relnamed f L) (relnamed f R).
Definition avoids_labels G B (zs:list nat) :=
 forall x a,live G x -> dead B x -> label G x=inr a -> ~In a zs.

Lemma relab_bisim f G H x y :
 bisim G H x y -> bisim (relab f G) (relab f H) x y.
Proof.
 intro P. exists (bisim G H). split;auto. intros u v Q.
 destruct (bisim_step Q) as [A [B [L M]]].
 split;[exact A|]. split;[exact B|]. split;[exact (f_equal (letter f) L)|exact M].
Qed.
Lemma relab_copy f G H i (A:copy_into G H i) : copy_into (relab f G) (relab f H) i.
Proof.
 intros x X. destruct (A x X) as [L R]. split;[exact (f_equal (letter f) L)|exact R].
Qed.
Lemma relab_board f (I:forall a b,f a=f b->a=b) D C G W (A:board_ok D C G W) :
 board_ok (relab f D) (relab f C) (relab f G) W.
Proof.
 destruct A as [[M [P Q]] [g [[[T F] U] [[N H] Y]]]]. split.
 - split;[exact M|]. split;apply relab_copy;auto.
 - split;[apply relab_ok;auto|]. split.
   + split;[split;[|exact F]|exact U]. intros x y R.
     destruct (T x y R) as [X [[a L] K]].
     split;[exact X|]. split;[exists (f a);exact (f_equal (letter f) L)|exact K].
   + split;[split|exact Y].
     * intros x y X Z L. apply N;[exact X|exact Z|exact (letter_inv f I _ _ L)].
     * intros x y X Z L D1 D2.
       exact (relab_bisim f (H x y X Z (letter_inv f I _ _ L) D1 D2)).
Qed.

Section Alpha.
Context {L R D E:named} {C G G':graph} {B B':board} {eta:nat->nat}.
Variable A:extension L R D E C G G' B B' eta.

Theorem relab_extension f (I:forall a b,f a=f b->a=b) :
 extension (relnamed f L) (relnamed f R) (relnamed f D) (relnamed f E)
     (relab f C) (relab f G) (relab f G') B B' eta.
Proof.
 constructor.
 - apply relab_ok;exact (ctx_ok A).
 - exact (relab_board f I (first_ok A)).
 - exact (relab_board f I (second_ok A)).
 - exact (paired A).
 - exact (eta_mate A).
 - split;[|exact (proj2 (compat A))]. intros x y a X Y U V.
   change (letter f (label L x)=inr a) in U.
   change (letter f (label R y)=inr a) in V.
   assert (J:label L x=label R y) by (apply (letter_inv f I);congruence).
   destruct (label L x) eqn:K;[discriminate|].
   pose proof (proj1 (compat A) x y _ X Y K (eq_sym J)) as O.
   destruct (B x),(B' y);simpl in *;auto using relab_bisim.
 - exact (f_equal (relab f) (out1 A)).
 - exact (f_equal (relab f) (out2 A)).
 - exact (residual A).
 - exact (inherited A).
Qed.

Lemma parallel_presence x y (X:live G x) (Y:live G' y) (T:label G x=label G' y) :
 keep B x=keep B' y.
Proof.
 pose proof (proj1 (first_ok A)) as P. pose proof (proj1 (second_ok A)) as Q.
 assert (M:forall z,live C z -> keep B z=keep B' z).
 { intros z Z. unfold keep,Wiring.keep. rewrite (proj2 (compat A) z Z). destruct (B z);auto. }
 destruct (part_cases P _ X) as [L1|C1].
 - destruct (part_cases Q _ Y) as [R1|C1].
   + pose proof (proj2 (part_left P _ L1)) as L2.
     pose proof (proj2 (part_left Q _ R1)) as R2.
     pose proof (inactive A x y L1 R1 ltac:(congruence)).
     unfold keep,Wiring.keep. destruct (B x),(B' y);auto;intuition congruence.
   + rewrite <- (M _ C1). destruct (part_right P _ C1) as [K K1].
     pose proof (proj2 (part_right Q _ C1)).
     exact (proj1 (proj1 (proj2 (proj2 (proj2 (first_ok A))))) x y X K ltac:(congruence)).
 - rewrite (M _ C1). destruct (part_right Q _ C1) as [K K1].
   pose proof (proj2 (part_right P _ C1)).
   exact (proj1 (proj1 (proj2 (proj2 (proj2 (second_ok A))))) x y K Y ltac:(congruence)).
Qed.
End Alpha.

Definition var_names G :=
 flat_map (fun x=>match label G x with inl _=>nil | inr a=>cons a nil end) (verts G).
Lemma has_name G a : In a (var_names G) <-> exists x,live G x /\ label G x=inr a.
Proof.
 unfold var_names; rewrite in_flat_map. split;intros [x [X L]];exists x;split;auto.
 - destruct (label G x);simpl in *;intuition congruence.
 - rewrite L. left;reflexivity.
Qed.
Definition active G W := flat_map
 (fun x=>match label G x with inl _=>nil
      | inr a=>if keep W x then nil else cons a nil end) (verts G).
Lemma active_bound G W a : In a (active G W) <-> bound G W (inr a).
Proof.
 unfold bound,active;rewrite in_flat_map;split.
 - intros [x [X L]]. exists x;split;auto. destruct (label G x);destruct (keep W x);
     simpl in *;intuition congruence.
 - intros [x [X [L T]]]. exists x. split;auto. rewrite L,T;left;auto.
Qed.
Lemma untouched (D:named) G G' B B' (O:graph_of D=output G B) (K:full G B)
 (P:forall x y,live G x -> live G' y -> label G x=label G' y -> keep B x=keep B' y)
 x a (X:live D x) (L:label D x=inr a) :
 ~In a (active G B) /\ ~In a (active G' B').
Proof.
 rewrite O in X,L. apply output_live in X as [X Z]. change (label G x=inr a) in L.
 rewrite !active_bound. split;intros [y [Y [T U]]].
 - pose proof (K x y X Y ltac:(congruence));congruence.
 - pose proof (P x y X Y ltac:(congruence));congruence.
Qed.

Definition exchange (A:list nat) n a :=
 if in_dec Nat.eq_dec a A then a+n else
 if n<=?a then if in_dec Nat.eq_dec (a-n) A then a-n else a else a.
Lemma exchange_invol A n (H:forall a,In a A -> a<n) a :
 exchange A n (exchange A n a)=a.
Proof.
 unfold exchange. destruct (in_dec Nat.eq_dec a A) as [I|I].
 - destruct (in_dec Nat.eq_dec (a+n) A) as [J|J];[specialize (H _ J);lia|].
   replace (a+n-n) with a by lia. destruct (n<=?a+n) eqn:E;[|apply Nat.leb_gt in E;lia].
   destruct in_dec;tauto.
 - destruct (n<=?a) eqn:E.
   + apply Nat.leb_le in E. destruct (in_dec Nat.eq_dec (a-n) A) as [J|J].
     * destruct in_dec;[lia|contradiction].
     * destruct (in_dec Nat.eq_dec a A);[contradiction|].
       rewrite (proj2 (Nat.leb_le n a) E). destruct in_dec;tauto.
   + destruct in_dec;[contradiction|]. rewrite E;auto.
Qed.

Lemma exact_relab f (D:named) (K:forall a,In a (var_names D) -> f a=a) :
 exact_names D (relnamed f D).
Proof.
 split;[split;[intro;reflexivity|]|reflexivity].
 intros x X. split;[|split;reflexivity]. change (label D x=letter f (label D x)).
 destruct (label D x) eqn:L;auto. simpl. rewrite K;auto. apply has_name. exists x;auto.
Qed.
Lemma quiet_exchange A n (D:named) (U:forall a,In a (var_names D) -> ~In a A)
 (H:forall a,In a (var_names D) -> a<n) :
 exact_names D (relnamed (exchange A n) D).
Proof.
 apply exact_relab. intros a M. unfold exchange. destruct in_dec as [T|T];[exfalso;exact (U a M T)|].
 destruct (n<=?a) eqn:E;auto. apply Nat.leb_le in E. specialize (H _ M). lia.
Qed.
Lemma far_exchange A n G W zs (U:incl (active G W) A) (H:forall a,In a zs -> a<n) :
 avoids_labels (relab (exchange A n) G) W zs.
Proof.
 intros x a X Y. change (letter (exchange A n) (label G x)=inr a -> ~In a zs).
 destruct (label G x) eqn:L;[discriminate|].
 assert (M:In n0 A).
 { apply U,active_bound. exists x;split;[exact X|split;[auto|apply Wiring.keep_iff;exact Y]]. }
 simpl. unfold exchange. destruct in_dec;[|contradiction]. intros E I. specialize (H _ I). injection E. lia.
Qed.
Theorem freshened {L R D E C G G' B B' eta}
 (A:extension L R D E C G G' B B' eta) (zs:list nat) :
 exists f, (forall a b,f a=f b->a=b) /\
 extension (relnamed f L) (relnamed f R) (relnamed f D) (relnamed f E)
     (relab f C) (relab f G) (relab f G') B B' eta /\
 exact_names D (relnamed f D) /\ exact_names E (relnamed f E) /\
 avoids_labels (relab f G) B zs /\ avoids_labels (relab f G') B' zs.
Proof.
 set (M:=(active G B++active G' B')%list).
 destruct (Fresh.high (M++var_names D++var_names E++zs)) as [n H].
 assert (J:forall a,In a M -> a<n) by (intros;apply H;apply in_or_app;auto).
 assert (I:forall a b,exchange M n a=exchange M n b -> a=b).
 { intros a b T. rewrite <- (@exchange_invol M n J a),T. apply exchange_invol;auto. }
 exists (exchange M n). split;auto. split;[exact (relab_extension A _ I)|].
 assert (N:forall a,In a zs -> a<n) by (intros;apply H;rewrite !in_app_iff;auto).
 split;[|split;[|split;apply far_exchange;auto;intros a T;apply in_or_app;auto]].
 - apply quiet_exchange;[|intros;apply H;rewrite !in_app_iff;auto].
   intros a T. apply has_name in T as [x [X L0]]. unfold M. rewrite in_app_iff.
   pose proof (@untouched D G G' B B' (out1 A) (proj1 (proj1 (proj2 (proj2 (proj2 (first_ok A))))))
      (parallel_presence A) x a X L0). tauto.
 - apply quiet_exchange;[|intros;apply H;rewrite !in_app_iff;auto].
   intros a T. apply has_name in T as [x [X L0]]. unfold M. rewrite in_app_iff.
   pose proof (@untouched E G' G B' B (out2 A) (proj1 (proj1 (proj2 (proj2 (proj2 (second_ok A))))))
      (fun y z Y Z J=>eq_sym (parallel_presence A z y Z Y (eq_sym J))) x a X L0). tauto.
Qed.
Lemma avoids_fresh G B K (T:legal G B) (U:avoids_labels G B (var_names K)) :
 CoherentStages.fresh_for G B K.
Proof.
 intros x y X [z Z] Y L. destruct (T _ _ Z) as [_ [[a R] _]].
 apply (U x a X (ex_intro _ z Z) R). apply has_name. exists y;split;auto. rewrite <- L;auto.
Qed.
