(* Avoidance for the finite set of private labels in a presentation.
   Simultaneous renaming fixes both endpoints on their live supports. *)
From Coq Require Import List Arith Bool Lia.
Require Import Wiring Sharing ChurchRosser Indexed Interface Monotonicity
 BoundNames Protocol NamedWeakening.
Require Fresh.
Set Implicit Arguments.

Definition finite_hygiene rules :=
 forall (m n:nat->bool) (l:list nat) (D E:named),
 (forall a,n a=true -> In a l) ->
 (forall a,m a=true -> n a=true) ->
 (forall a,n a=true -> m a=false -> ~occurs D a /\ ~occurs E a) ->
 travel rules m D E -> travel rules n D E.

Lemma relab_index f D E (I:indexed D E) : indexed (relnamed f D) (relnamed f E).
Proof.
 destruct I as [[A B] [C H]]. split.
 - split;intros x X.
   + destruct (A _ X) as [y Y]. exists y;exact (relab_bisim f Y).
   + destruct (B _ X) as [y Y]. exists y;exact (relab_bisim f Y).
 - split;[exact C|intros x y M;exact (relab_bisim f (H x y M))].
Qed.
Lemma relab_raw rules (V:variants rules) f (I:forall a b,f a=f b -> a=b) D E
 (R:raw rules D E) : raw rules (relnamed f D) (relnamed f E).
Proof.
 destruct R as [L [R [T [C [G [G' [W [W' [eta A]]]]]]]]].
 exists (relnamed f L),(relnamed f R). split;[apply V;auto|].
 exists (relab f C),(relab f G),(relab f G'),W,W',eta. exact (relab_extension A f I).
Qed.

Section Transport.
Variables (m n:nat->bool) (f:nat->nat).
Variable I:forall a b,f a=f b -> a=b.
Variable M:forall a,m a=true -> f a=a.
Variable N:forall a,m a=false -> n (f a)=false.

Lemma relab_free D (H:free m D) : free n (relnamed f D).
Proof.
 intros x a X. change (letter f (label D x)=inr a -> n a=false).
 destruct (label D x) eqn:E;[discriminate|]. intro J. injection J as J.
 rewrite <-J. apply N. exact (H x _ X E).
Qed.
Lemma relab_toll G a (Y:n a=true) :
 toll (relab f G) a=if m a then toll G a else 0.
Proof.
 unfold toll. change (length (filter (fun x=>if tag_eq (letter f (label G x)) (inr a) then true else false)
    (heads G)) = if m a then length (filter (fun x=>if tag_eq (label G x) (inr a) then true else false) (heads G)) else 0).
 induction (heads G) as [|x l T].
 - destruct (m a);auto.
 - cbn [filter]. destruct (label G x) as [k|k].
   + simpl letter. destruct (tag_eq (inl k) (inr a));[discriminate|exact T].
   + cbn [letter]. destruct (m a) eqn:E.
     * pose proof (M E) as A. destruct tag_eq as [P|P],tag_eq as [Q|Q];simpl;try congruence.
       exfalso;apply Q. f_equal. apply I;congruence.
     * destruct tag_eq as [P|P];[|exact T]. injection P as P. destruct (m k) eqn:R.
       -- specialize (M R);congruence.
       -- specialize (N R);congruence.
Qed.

Variable rules:Rel named.
Variable V:variants rules.
Lemma relab_link D E (A:link rules m D E) :
 link rules n (relnamed f D) (relnamed f E).
Proof.
 destruct A as [T|[R S]].
 - left;apply relab_index;auto.
 - right;split;[apply relab_raw;auto|].
   intros a K. change (toll (relab f D) a=toll (relab f E) a).
   rewrite !relab_toll;auto. destruct (m a) eqn:E0;auto.
Qed.
Lemma relab_travel D E (A:travel rules m D E) : travel rules n (relnamed f D) (relnamed f E).
Proof.
 destruct A as [D0 [E0 T]]. split;[apply relab_free;auto|split;[apply relab_free;auto|]].
 clear D0 E0. induction T as [x|x y z A T IH];[constructor|].
 eapply go;[|exact IH]. destruct A as [[X [Y U]]|[Y [X U]]].
 - left;split;[apply relab_free|split;[apply relab_free|apply relab_link]];auto.
 - right;split;[apply relab_free|split;[apply relab_free|apply relab_link]];auto.
Qed.
End Transport.

Definition fixed (m n:nat->bool) b a := (a<?b) && (negb (n a) || m a).
Definition scatter m n b a := if fixed m n b a then a else b+a.
Lemma scatter_inj m n b a c : scatter m n b a=scatter m n b c -> a=c.
Proof.
 unfold scatter. destruct (fixed m n b a) eqn:E,(fixed m n b c) eqn:F;try lia.
 - apply andb_true_iff in E as [E _]. apply Nat.ltb_lt in E;lia.
 - apply andb_true_iff in F as [F _]. apply Nat.ltb_lt in F;lia.
Qed.
Lemma fixed_end m n b (D:named) (B:forall a,In a (var_names D) -> a<b)
 (U:forall a,n a=true -> m a=false -> ~occurs D a) :
 indexed D (relnamed (scatter m n b) D).
Proof.
 apply rename_index,reindex_rename,exact_relab. intros a A.
 unfold scatter,fixed. rewrite (proj2 (Nat.ltb_lt _ _) (B a A)).
 destruct (n a) eqn:N,(m a) eqn:M;auto.
 exfalso;apply (U a N M). apply has_name;auto.
Qed.
Theorem clean rules (V:variants rules) : finite_hygiene rules.
Proof.
 intros m n l D E B U K P.
 destruct (Fresh.high (l++var_names D++var_names E)) as [b H].
 assert (C:forall a,n a=true -> a<b).
 { intros a N. apply H,in_or_app;left;auto. }
 assert (M:forall a,m a=true -> scatter m n b a=a).
 { intros a T. unfold scatter,fixed.
   rewrite (proj2 (Nat.ltb_lt _ _) (C _ (U _ T))),T,orb_true_r;reflexivity. }
 assert (N:forall a,m a=false -> n (scatter m n b a)=false).
 { intros a T. unfold scatter. destruct (fixed m n b a) eqn:F.
   - apply andb_true_iff in F as [_ F]. rewrite T,orb_false_r in F. apply negb_true_iff;auto.
   - destruct (n (b+a)) eqn:J;auto. specialize (C _ J);lia. }
 pose proof (@relab_travel m n (scatter m n b) (scatter_inj m n b) M N rules V D E P) as W.
 assert (X:indexed D (relnamed (scatter m n b) D)).
 { apply fixed_end;[intros;apply H;rewrite !in_app_iff;auto|intros a J T;apply (K a J T)]. }
 assert (Y:indexed E (relnamed (scatter m n b) E)).
 { apply fixed_end;[intros;apply H;rewrite !in_app_iff;auto|intros a J T;apply (K a J T)]. }
 eapply travel_join;[apply travel_reverse;exact (travel_index rules (proj1 W) (named_sym X))|].
 eapply travel_join;[exact W|exact (travel_index rules (proj1 (proj2 W)) (named_sym Y))].
Qed.
