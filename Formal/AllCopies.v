(* From the tested subfamilies to a conversion on the entire family.
   Every subfamily uses only its own private parameters. Freshening
   allows the larger mask to be imposed before other copies are added. *)
From Coq Require Import List Arith Bool Permutation.
Require Import Sharing Indexed ChurchRosser Interface Frames Tests Covers
 BoundNames Protocol NamedWeakening Hygiene CutPlan Comparisons Batches.
Import ListNotations.
Set Implicit Arguments.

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
