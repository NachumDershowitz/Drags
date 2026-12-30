(* The occurrence proof works on presentations with a separate named
   owner for every root. A guard on a physical product describes which
   parameters have equal demand in the physical endpoints. It is never
   computed on their split presentations. Outside the unit fragment a
   common multiplicity can still be carried through a frame as one group.
   The local operations on concrete witnesses are separated from the
   construction of the full finite test below. *)
From Coq Require Import List Arith Lia Bool Permutation.
Require Import Sharing ChurchRosser Indexed Interface Frames Draw Layout Tests Covers
 Protocol BoundNames Reattach Lift CutPlan Comparisons Projection RestoreSound
 Composition Normalize Allocation MakeTrial MakeCopies Batches NamedWeakening
 Hygiene Reunion Stack StackSound StackProject Single Monotonicity.
Require Fresh.
Import ListNotations.
Set Implicit Arguments.
Definition operation := (nat->bool) -> named -> named -> named -> named -> Prop.
Definition singles (D:named) := forall x,rooted D x -> roots D x=1.
Definition inner_plan D E P Q :=
 exists f, supported f D /\ family_draw f D P /\ family_draw f E Q.
Definition cuttable f zs :=
 count f=1 /\ enumerates f zs /\
 (forall a,remove_label f a=true -> exists z,redirect f 0 a=inr z /\ outside f 0 z) /\
 passive f.
Section Semantics.
Variable op:operation.
Definition plug D E P Q := exists m,op m D E P Q.
Definition named_steps := step renaming indexed plug.
Definition named_joins := joins renaming indexed plug.
Definition generated := cong renaming indexed plug.
Definition direct (rules:Rel named) (m:nat->bool) D E :=
 exists L R,rules L R /\ op m L R D E.
Definition link rules m D E := indexed D E \/ direct rules m D E.
Definition travel rules m D E :=
 free m D /\ free m E /\
 convert (fun X Y=>free m X /\ free m Y /\ link rules m X Y) D E.
Record local_laws : Prop := {
 residual_names : forall m L R D E,op m L R D E -> aligned D E;
 describe : forall L R D E,face L R -> plug L R D E ->
                 face D E /\ inner_plan L R D E;
 beside_one : forall rules,variants rules -> forall m D E K P Q,
   direct rules m D E -> free m K -> distinct_roots D K ->
   together D K P -> together E K Q -> direct rules m P Q;
 relabel_one : forall rules,variants rules -> forall (m n:nat->bool) (f:nat->nat),
   (forall a b,f a=f b -> a=b) ->
   (forall a,m a=true -> f a=a) -> (forall a,m a=false -> n (f a)=false) ->
   forall D E,direct rules m D E -> direct rules n (relnamed f D) (relnamed f E);
 reconnect_one : forall rules,variants rules -> forall f zs D E P Q,
   cuttable f zs -> free (remove_label f) D -> free (remove_label f) E ->
   direct rules (remove_label f) D E -> budget f D zs ->
   drawn f D P -> drawn f E Q -> exists m,direct rules m P Q
}.
Variable laws:local_laws.

Lemma direct_conversion rules m P Q : direct rules m P Q -> convert (named_steps rules) P Q.
Proof.
 intros [L [R [H K]]]. apply one_step;left;right.
 exists L,R,P,Q. split;auto. split;[exists m;exact K|].
 split;apply reindex_rename;split;[split;[reflexivity|auto]|reflexivity|split;[reflexivity|auto]|reflexivity].
Qed.
Lemma travel_link rules m D E : free m D -> free m E -> link rules m D E -> travel rules m D E.
Proof.
 intros P Q H. split;auto. split;auto. apply one_step;left;auto.
Qed.
Lemma travel_reverse rules m D E : travel rules m D E -> travel rules m E D.
Proof. intros [A [B C]];split;auto. split;auto;apply conv_sym;auto. Qed.
Lemma travel_join rules m D E F : travel rules m D E -> travel rules m E F -> travel rules m D F.
Proof.
 intros [A [_ C]] [_ [B H]];split;auto. split;auto;eapply chain;eauto.
Qed.
Lemma travel_index rules m D E : free m D -> indexed D E -> travel rules m D E.
Proof. intros P I. apply travel_link;[auto|eapply free_index;eauto|left;auto]. Qed.

Definition weakening rules :=
 forall mask D E K P Q,
 travel rules mask D E -> free mask K -> distinct_roots D K ->
 together D K P -> together E K Q -> travel rules mask P Q.

Lemma link_aligned rules m D E : link rules m D E -> aligned D E.
Proof.
 intros [I|[L [R [_ A]]]].
 - exact (proj1 (proj2 I)).
 - exact (residual_names laws A).
Qed.
Lemma weak_link rules (V:variants rules) m D E K P Q
 (H:free m K) (U:distinct_roots D K) (A:free m D) (B:free m E)
 (I:together D K P) (J:together E K Q) (L:link rules m D E) : travel rules m P Q.
Proof.
 destruct L as [T|R].
 - exact (travel_index rules (sum_free A H I) (same_together I (keep_together T (named_refl K) J))).
 - apply travel_link;[exact (sum_free A H I)|exact (sum_free B H J)|].
   right. exact (beside_one laws V R H U I J).
Qed.
Theorem weaken rules (V:variants rules) : weakening rules.
Proof.
 intros m D E K P Q [A [B F]] H U I J. revert P A U I J B.
 induction F as [x|x y z L F IH];intros P A U I J B.
 - exact (travel_index rules (sum_free A H I) (same_together I J)).
 - destruct L as [[G [Y L]]|[Y [G L]]].
   + pose proof (distinct_keep (link_aligned L) U) as T.
     destruct (sum_exists T) as [M N]. eapply travel_join.
     * exact (weak_link V H U A Y I N L).
     * exact (IH M Y T N J B).
   + pose proof (distinct_back U (link_aligned L)) as T.
     destruct (sum_exists T) as [M N]. eapply travel_join.
     * apply travel_reverse;exact (weak_link V H T Y A N I L).
     * exact (IH M Y T N J B).
Qed.
Definition finite_hygiene rules :=
 forall (m n:nat->bool) (l:list nat) (D E:named),
 (forall a,n a=true -> In a l) ->
 (forall a,m a=true -> n a=true) ->
 (forall a,n a=true -> m a=false -> ~occurs D a /\ ~occurs E a) ->
 travel rules m D E -> travel rules n D E.

Section Transport.
Variables (m n:nat->bool) (f:nat->nat).
Variable I:forall a b,f a=f b -> a=b.
Variable M:forall a,m a=true -> f a=a.
Variable N:forall a,m a=false -> n (f a)=false.

Variable rules:Rel named.
Variable V:variants rules.
Lemma relab_link D E (A:link rules m D E) :
 link rules n (relnamed f D) (relnamed f E).
Proof.
 destruct A as [T|R].
 - left;apply relab_index;auto.
 - right;exact (relabel_one laws V n f I M N R).
Qed.
Lemma relab_travel D E (A:travel rules m D E) : travel rules n (relnamed f D) (relnamed f E).
Proof.
 destruct A as [D0 [E0 T]]. split;[apply (@relab_free m n f N);auto|split;[apply (@relab_free m n f N);auto|]].
 clear D0 E0. induction T as [x|x y z A T IH];[constructor|].
 eapply go;[|exact IH]. destruct A as [[X [Y U]]|[Y [X U]]].
 - left;split;[apply (@relab_free m n f N)|split;[apply (@relab_free m n f N)|apply relab_link]];auto.
 - right;split;[apply (@relab_free m n f N)|split;[apply (@relab_free m n f N)|apply relab_link]];auto.
Qed.
End Transport.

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

Section Mixed.
Variable A:piece->named.
Variable U:list nat.
Hypothesis O:owns A U.
Variable m:nat->bool.
Hypothesis Gd:guarded A U m.
Local Lemma perm_legal l r (K:Permutation l r) (L:Covers.legal U l) : Covers.legal U r.
Proof.
 destruct L as [I D]. split.
 - intros x X. apply I. eapply Permutation_in;[exact (Permutation_sym K)|exact X].
 - exact (Permutation_NoDup K D).
Qed.
Local Lemma split_legal l r (L:Covers.legal U (ids (l++r))) :
 Covers.legal U (ids l) /\ Covers.legal U (ids r) /\ (forall x, In x (ids l) -> ~In x (ids r)).
Proof.
 rewrite ids_app in L. destruct L as [I D].
 split;[split;[intros x X;apply I,in_or_app;auto|eapply NoDup_app_remove_r;exact D]|].
 split;[split;[intros x X;apply I,in_or_app;auto|eapply NoDup_app_remove_l;exact D]|].
 intros x X Y. apply in_split in Y as [a [b E]]. rewrite E,app_assoc in D.
 apply (NoDup_remove_2 _ _ _ D). apply in_or_app;left. apply in_or_app;auto.
Qed.

Variable rules:Rel named.
Hypothesis W:weakening rules.
Definition exchange l r :=
 Permutation (ids l) (ids r) /\
 (Covers.legal U (ids l) -> exists P Q,forms A l P /\ forms A r Q /\ travel rules m P Q).

Theorem exchange_stable : stable U exchange.
Proof.
 constructor.
 - intros a b K. split;[apply Permutation_map;auto|].
   intros J. destruct (materialize O a J) as [P F].
   exists P,P. split;[exact F|]. split;[exact (forms_perm K F)|].
   apply travel_index;[exact (forms_free Gd F J)|apply named_refl].
 - intros a b [K H]. split;[apply Permutation_sym;auto|].
   intros J. destruct (H (perm_legal (Permutation_sym K) J)) as [P [Q [F [G V]]]].
   exists Q,P. auto using travel_reverse.
 - intros a b c [K H] [L S]. split;[exact (Permutation_trans K L)|].
   intros J. destruct (H J) as [P [Q [F [G V]]]].
   destruct (S (perm_legal K J)) as [Q' [R [G' [B T]]]].
   exists P,R. split;auto. split;auto.
   eapply travel_join;[exact V|]. eapply travel_join;[|exact T].
   exact (travel_index rules (proj1 (proj2 V)) (forms_unique G G')).
 - intros a b t [K H] E J.
   split;[rewrite !ids_app,E;apply Permutation_refl|]. intros _.
   destruct (split_legal a t J) as [La [Lt Dis]].
   destruct (H La) as [P [Q [F [G V]]]].
   destruct (materialize O t Lt) as [R B].
   assert (D:distinct_roots P R).
   { intros x y X Y N. pose proof (represented O F La X) as M. rewrite N in M.
     exact (Dis _ M (represented O B Lt Y)). }
   assert (D':distinct_roots Q R).
   { intros x y X Y N. pose proof (represented O G (perm_legal K La) X) as M.
     rewrite N,<-E in M. exact (Dis _ M (represented O B Lt Y)). }
   destruct (@sum_exists _ _ D) as [X S],(@sum_exists _ _ D') as [Y T].
   exists X,Y. split;[exact (forms_append F B S)|].
   split;[exact (forms_append G B T)|].
   exact (@W _ _ _ _ _ _ V (forms_free Gd B Lt) D S T).
Qed.
End Mixed.
Section Labels.
Context {D0:graph} {D X:named} {t:trial} {p:nat->nat->nat} {c:nat}.
Hypothesis Draw:drawn (slice D0 t p c) D X.
Local Lemma slice_names x (R:rooted X x) :
 name X x=c /\ exists y,live D y /\ label D y=label X x.
Proof.
 destruct Draw as [s [V _]].
 destruct (root_out V R) as [a [B Y]].
 cbn [register slice] in B. destruct (Nat.eq_dec (name X x) c);[|discriminate].
 split;auto.
 destruct (reserve t c) as [[n k]|] eqn:N;[|discriminate].
 inversion B;subst a.
 destruct (root_in V c ltac:(cbn [register slice];destruct (Nat.eq_dec c c);[rewrite N;reflexivity|contradiction]))
   as [[y [H [E0 K]]] _].
 exists y. cbn [locate] in Y. cbn in E0. rewrite <-E0,(owner_ok V H) in Y.
 split;[exact (proj1 H)|]. rewrite <-Y.
 symmetry. exact (proj1 (proj2 (inside_data V y (nonempty _) (proj1 H) K))).
Qed.
Local Lemma slice_label v (O:occurs X v) :
 occurs D v \/ exists a,active D0 t c a /\ v=p c a.
Proof.
 destruct Draw as [s [V _]],O as [x [R H]].
 destruct (exhaustive V _ R) as [i [I [[y [Y [K <-]]]|[a [A <-]]]]].
 - left;exists y. rewrite (proj1 (proj2 (inside_data V y I Y K))) in H. auto.
 - right;exists a;split;auto.
   rewrite (proj1 (proj2 (outside_data V a I A))) in H. inversion H;auto.
Qed.
End Labels.

Section AllCopies.
Context {rules:Rel named} {D E:named} {q:nat->nat} {t:trial}
 {p:nat->nat->nat} {A:piece->named} {m:nat->bool}.
Let e:=sample t.
Let U:=universe e.
Hypotheses (V:variants rules) (F:family D q t) (N:NoDup U)
 (I:incl (eligible e) U) (B:NoDup (eligible e))
 (H:covers (pos e) (hits e) (eligible e))
 (P:private D E p) (C:copies D E t p A) (M:exact_mask D t p U m).
Local Lemma either_slice c b (J:In c U) :
 exists K:named, drawn (slice D t p c) K (A (c,b)) /\ (forall i a,~occurs K (p i a)).
Proof.
 destruct b;[exists E|exists D];split;apply C || apply P;auto.
Qed.
Local Lemma copy_owners : owns A U.
Proof.
 intros [c b] x J R. destruct (either_slice c b J) as [K [T _]].
 exact (proj1 (slice_names T R)).
Qed.
Local Lemma copy_guards : guarded A U m.
Proof.
 intros [c b] J x v R L. destruct (either_slice c b J) as [K [T Fresh]].
 destruct (proj2 (slice_names T R)) as [y [Y H0]].
 destruct (m v) eqn:Dv;auto. destruct (proj1 (M _) Dv) as [i [a [_ [_ ->]]]].
 exfalso;apply (@Fresh i a). exists y;split;congruence.
Qed.
Local Lemma missing_parameter l n b X
 (Small:incl l U) (Local:exact_mask D t p l n)
 (S:forms A (CutPlan.side b l) X) v (Big:m v=true) (Absent:n v=false) :
 ~occurs X v.
Proof.
 intros [x [R Label]].
 destruct (proj1 (proj2 S) x R) as [z [y [Y L]]].
 apply in_map_iff in Y as [c [<- J]].
 destruct (either_slice c b (Small _ J)) as [K [T Fresh]].
 destruct (bisim_step L) as [R' [_ [Z _]]].
 assert (O:occurs (A (c,b)) v) by (exists y;split;congruence).
 destruct (slice_label T O) as [O'|[a [Active E0]]].
 - destruct (proj1 (M _) Big) as [i [a [_ [_ E1]]]].
   rewrite E1 in O'. exact (@Fresh i a O').
 - assert (n v=true) by (apply Local;exists c,a;auto). congruence.
Qed.
Local Lemma tested_batch l (Small:incl l U) (Test:comparison rules D t p A l) :
 converts (exchange A U m rules) l.
Proof.
 unfold converts,exchange. rewrite !side_ids. split;[apply Permutation_refl|].
 intros _. destruct (make_mask D t p l) as [n Local].
 destruct (Test n Local) as [X [Y [L [R T]]]].
 exists X,Y. split;auto. split;auto.
 eapply (@clean rules V n m (params D t p U) X Y);[| | |exact T].
 - intros v Big;apply params_spec,M;auto.
 - intros v Y0. destruct (proj1 (Local _) Y0) as [c [a [J Q]]].
   apply M;exists c,a;auto.
 - intros v Big Absent. split;[eapply (missing_parameter false Small Local L)|eapply (missing_parameter true Small Local R)];auto.
Qed.
Local Lemma full_exchange (Test:comparisons rules D q t p A) :
 converts (exchange A U m rules) U.
Proof.
 pose proof (@exchange_stable A U copy_owners m copy_guards rules (weaken V)) as S.
 unfold comparisons in Test;fold e in Test.
 change (covers (pos e) (hits e) (eligible e)) in H.
 destruct (pos e) as [|i r] eqn:Z.
 - apply (singletons S);[split;[apply incl_refl|auto]|].
   intros c J. apply tested_batch;[intros y [<-|[]];auto|exact (Test c J)].
 - eapply cover_conversion;[exact S|exact N|exact I|exact H| |exact B].
   intros l J K Min Len.
   assert (Small:incl l U) by (eapply incl_tran;eauto).
   destruct (Test l Small K (fun c Y=>selected F c (J c Y)) Min Len) as [Base Extra].
   split;[exact (tested_batch Small Base)|].
   intros c Y NotIn _. apply tested_batch;[apply incl_cons;auto|exact (Extra c Y NotIn)].
Qed.
Local Lemma family_result (Test:comparisons rules D q t p A) :
 exists X Y,forms A (CutPlan.side false U) X /\ forms A (CutPlan.side true U) Y /\
 travel rules m X Y.
Proof.
 apply (proj2 (full_exchange Test)). rewrite side_ids;split;[apply incl_refl|auto].
Qed.
End AllCopies.

Theorem family_travel rules D E q t p A m :
 variants rules -> family D q t -> NoDup (universe (sample t)) ->
 incl (eligible (sample t)) (universe (sample t)) ->
 NoDup (eligible (sample t)) ->
 covers (pos (sample t)) (hits (sample t)) (eligible (sample t)) ->
 private D E p -> copies D E t p A -> exact_mask D t p (universe (sample t)) m ->
 comparisons rules D q t p A ->
 exists X Y,forms A (CutPlan.side false (universe (sample t))) X /\
 forms A (CutPlan.side true (universe (sample t))) Y /\ travel rules m X Y.
Proof. intros. eapply family_result;eauto. Qed.
Section LiftCut.
Context {rules:Rel named} {f:plan} {zs:list nat}.
Hypotheses (V:variants rules) (I:count f=1) (Z:enumerates f zs)
 (T:forall a,remove_label f a=true -> exists z,redirect f 0 a=inr z /\ outside f 0 z)
 (N:passive f).
Lemma bound_at D : binds_out f D.
Proof. intros a _ H. auto. Qed.
Lemma lift_link D E P Q :
 free (remove_label f) D -> free (remove_label f) E ->
 link rules (remove_label f) D E ->
 budget f D zs -> drawn f D P -> drawn f E Q ->
 convert (named_steps rules) P Q.
Proof.
 intros U U' [M|B] J Draw1 Draw2.
 - apply one_step;left;left;exact (draw_index M Draw1 Draw2).
 - destruct (reconnect_one laws V (conj I (conj Z (conj T N))) U U' B J Draw1 Draw2)
     as [m L]. exact (direct_conversion L).
Qed.
Lemma lift_path D E P Q :
 budget f D zs -> drawn f D P -> drawn f E Q ->
 travel rules (remove_label f) D E -> convert (named_steps rules) P Q.
Proof.
 intros J A B [_ [_ H]]. revert P J A.
 induction H as [x|x y z Step Tail IH];intros P J A.
 - apply one_step;left;left;exact (draw_index (named_refl x) A B).
 - assert (L:aligned x y).
   { destruct Step as [[_ [_ K]]|[_ [_ K]]];[|apply rev_align];exact (link_aligned K). }
   assert (U:free (remove_label f) y) by (destruct Step;tauto).
   pose proof (cut_transfer I (plan_sound A) L (free_unrooted f U) (bound_at y)) as S.
   destruct (plan_drawn S) as [R C].
   pose proof (budget_transfer L J) as J'.
   eapply chain;[|exact (IH B R J' C)].
   destruct Step as [[D1 [D2 M]]|[D2 [D1 M]]].
   + exact (lift_link D1 D2 M J A C).
   + apply conv_sym;exact (lift_link D2 D1 M J' C A).
Qed.
End LiftCut.

Theorem lift_travel rules f zs D E P Q :
 variants rules -> count f=1 -> enumerates f zs ->
 (forall a,remove_label f a=true -> exists z,redirect f 0 a=inr z /\ outside f 0 z) ->
 passive f -> budget f D zs -> drawn f D P -> drawn f E Q ->
 travel rules (remove_label f) D E -> convert (named_steps rules) P Q.
Proof. intros. eapply lift_path;eauto. Qed.
Lemma enclose rules X Y P Q : indexed X P -> indexed Y Q ->
 convert (named_steps rules) P Q -> convert (named_steps rules) X Y.
Proof.
 intros I J K. eapply chain;[apply one_step;left;left;exact I|].
 eapply chain;[exact K|apply one_step;right;left;exact J].
Qed.
Theorem reunite rules f q l D E X Y t p m d A Z W
 (R:variants rules) (F:face D E) (B:drawn f D X) (C:drawn f E Y)
 (L:allocation f q l) (T:specifies f q l t) (N:private D E p)
 (J:forall c a,d (p c a)=(c,a)) (K:forall c a,~In (p c a) (outer_vars f l))
 (M:exact_mask D t p (universe (sample t)) m) (H:copies D E t p A)
 (G:forms A (side false (universe (sample t))) Z)
 (I:forms A (side true (universe (sample t))) W)
 (V:travel rules m Z W) : convert (named_steps rules) X Y.
Proof.
 pose proof (fun c h=>proj1 (H c h)) as D1.
 pose proof (fun c h=>proj2 (H c h)) as E1.
 destruct N as [N [N' _]].
 destruct (@restore_sound f q l D D t p m d A false Z (plan_sound B) L T
     (face_self D) N J M D1 G) as [S [Budget Bind]].
 destruct (@restore_sound f q l D E t p m d A true W (plan_sound C) L T
     F N' J M E1 I) as [S' _].
 destruct (plan_drawn S) as [P O],(plan_drawn S') as [Q O'].
 pose proof (@project f q l D D X t p m d false A Z P L T (face_self D) N J M D1 G B O) as P1.
 pose proof (@project f q l D E Y t p m d true A W Q L T F N' J M E1 I C O') as P2.
 apply (enclose (named_sym P1) (named_sym P2)).
 apply (@lift_travel rules (restore f l m d) (replicas l) Z W P Q R eq_refl
    (conj (reps_unique L) (fun _=>iff_refl _)) Bind (@passive_out f l p D t m d _ M K)
    Budget O O' V).
Qed.

Theorem compose_occurrences D E P Q X Y :
 face D E -> plug D E P Q -> framed P Q X Y ->
 exists U V,framed D E U V /\ indexed X U /\ indexed Y V.
Proof.
 intros F B H.
 destruct (describe laws F B) as [Z [f [S [W W']]]].
 destruct (present Z H) as [g [T [J J']]].
 destruct (tags F) as [L [A A']].
 pose proof (stack_sound A W (plan_sound J)) as O.
 destruct (plan_drawn O) as [U M]. destruct (plan_available O F) as [V N].
 exists U,V. split.
 - eapply drawing; [exact F|exact (stack_supported A W S T)|exact (plan_available O)|exact M|exact N].
 - split;[exact (stack_indexed A W J M)|exact (stack_indexed A' W' J' N)].
Qed.
Definition safe rules := secure renaming indexed plug rules face framed.

Theorem tested_frames rules (R:variants rules) D E :
 passes_test rules D E -> safe rules D E.
Proof.
 intros [F [q [Q Pass]]]. split;[exact F|]. intros U V H.
 destruct (normalize F H) as [f [X [Y [S [B [C [P [P' K]]]]]]]].
 apply (enclose P P').
 pose proof (plan_sound B) as L.
 destruct (@allocate f D q L Q) as [l Alloc].
 destruct (@make_trial f q l D L S K Q Alloc)
     as [t [T [Family [Distinct [Sub [Unique Cover]]]]]].
 destruct (fresh_alphabet D E (outer_vars f l)) as [p [d [N [J O]]]].
 destruct (@make_copies f q l D E t p F L Q Alloc T Family) as [A Copies].
 destruct (make_mask D t p (universe (sample t))) as [m M].
 pose proof (Pass t p A Family Distinct N Copies) as Test.
 destruct (@family_travel rules D E q t p A m R Family Distinct Sub Unique Cover N Copies M Test)
     as [Z [W [G [I Path]]]].
 exact (@reunite rules f q l D E X Y t p m d A Z W R F B C Alloc T N J O M Copies G I Path).
Qed.
Section Closure.
Variable rules:Rel named.
Lemma safe_index D E : indexed D E -> safe rules D E.
Proof.
 intros S. split;[apply share_face;auto|]. intros P Q B.
 apply one_step;left;left. exact (frame_indexed S B).
Qed.
Lemma safe_sym D E : safe rules D E -> safe rules E D.
Proof.
 intros [I C];split;[now apply face_rev|].
 intros P Q B;apply conv_sym,C,frame_back;auto.
Qed.
Lemma safe_trans D E K : safe rules D E -> safe rules E K -> safe rules D K.
Proof.
 intros [I C] [J D1]. split;[exact (face_chain I J)|].
 intros P Q B. destruct (frame_interpolate I J B) as [T [G H]].
 eapply chain;[exact (C _ _ G)|exact (D1 _ _ H)].
Qed.
Lemma safe_context D E X Y : safe rules D E -> plug D E X Y -> safe rules X Y.
Proof.
 intros [I C] H. split;[exact ((proj1 (describe laws I H)))|].
 intros P Q B. destruct (@compose_occurrences D E X Y P Q I H B) as [U [V [G [M N]]]].
 exact (enclose M N (C _ _ G)).
Qed.
Hypothesis R:variants rules.
Lemma safe_link X Y :
 named_steps (fun l r=>rules l r /\ passes_test rules l r) X Y -> safe rules X Y.
Proof.
 intros [S|[l [r [u [v [[_ Test] [B [L H]]]]]]]];[apply safe_index;auto|].
 eapply safe_trans;[apply safe_index;exact (rename_index L)|].
 eapply safe_trans;[eapply safe_context;[exact (tested_frames R Test)|exact B]|].
 apply safe_sym,safe_index;exact (rename_index H).
Qed.
Lemma safe_path X Y :
 convert (named_steps (fun l r=>rules l r /\ passes_test rules l r)) X Y -> safe rules X Y.
Proof.
 induction 1;[apply safe_index,named_refl|]. eapply safe_trans;[|exact IHpath].
 destruct H;[|apply safe_sym];apply safe_link;auto.
Qed.
Variable eqns:Rel named.
Hypothesis T:presentation rules eqns.
Theorem frame_closure X Y : generated eqns X Y -> safe rules X Y.
Proof.
 induction 1.
 - destruct (@T _ _ H);[exact (tested_frames R H0)|exact (safe_path H0)].
 - apply safe_index;auto.
 - apply safe_index,rename_index;auto.
 - apply safe_index,named_refl.
 - apply safe_sym;auto.
 - eapply safe_trans;eauto.
 - eapply safe_context;eauto.
Qed.
Theorem completeness_conversion X Y : generated eqns X Y -> convert (named_steps rules) X Y.
Proof.
 intros G. exact (proj2 (frame_closure G) X Y (unchanged X Y)).
Qed.
End Closure.
Theorem lemma91 (eqns rules:Rel named) :
 variants rules -> modulo_confluence renaming indexed plug rules ->
 presentation rules eqns -> forall D E,generated eqns D E -> named_joins rules D E.
Proof.
 intros R C T D E G.
 destruct (proj1 (confluence_join (modulo_paths C) D E) (completeness_conversion R T G))
   as [Z [A B]]. exists Z,Z. split;auto. split;auto. apply named_refl.
Qed.
Theorem theorem89 (eqns rules:Rel named) :
 variants rules -> modulo_confluence renaming indexed plug rules ->
 presentation rules eqns ->
 (forall l r,rules l r -> generated eqns l r) ->
 forall D E,generated eqns D E <-> named_joins rules D E.
Proof.
 intros R C T S D E;split.
 - exact (@lemma91 eqns rules R C T D E).
 - exact (@lemma90 named renaming indexed plug eqns rules S D E).
Qed.

Definition single_test rules D E :=
 face D E /\ forall t p A,
    family D (fun _=>1) t -> NoDup (universe (sample t)) ->
    private D E p -> copies D E t p A -> comparisons rules D (fun _=>1) t p A.
Lemma single_test_pass rules D E : single_test rules D E -> passes_test rules D E.
Proof.
 intros [F H]. split;auto. exists (fun _=>1). split;auto.
 intros x [_ U]. lia.
Qed.
Definition occurrence_test rules D E := singles D /\ single_test rules D E.
Definition presented rules eqns := forall D E,eqns D E -> occurrence_test rules D E \/
 convert (named_steps (fun x y=>rules x y /\ occurrence_test rules x y)) D E.
Lemma occurrence_presentation rules (eqns:Rel named) : presented rules eqns -> presentation rules eqns.
Proof.
 intros T D E Q. destruct (T D E Q) as [[_ H]|V].
 - left;apply single_test_pass;auto.
 - right. clear Q. induction V;[constructor|].
   eapply go;[|exact IHV].
   destruct H as [H|H];[left|right];destruct H as [K|[L [R [P [Z [[I [_ S]] G]]]]]];
   [left;auto|right;exists L,R,P,Z|left;auto|right;exists L,R,P,Z];
   split;auto;split;auto;apply single_test_pass;auto.
Qed.
Theorem occurrence89 (eqns rules:Rel named) :
 variants rules -> modulo_confluence renaming indexed plug rules ->
 presented rules eqns ->
 (forall l r,rules l r -> generated eqns l r) ->
 forall D E,generated eqns D E <-> named_joins rules D E.
Proof.
 intros R C T S. exact (theorem89 R C (occurrence_presentation T) S).
Qed.
End Semantics.
