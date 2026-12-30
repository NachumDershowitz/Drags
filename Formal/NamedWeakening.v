(* Weakening for conversions with an arbitrary set of protected variables.
   Literal sums are chosen only at a single link. Across a path we use
   named sharing, so the same vertex names need not be fresh throughout. *)
From Coq Require Import List Arith Bool Lia Permutation.
Require Import Wiring Sharing Sums ChurchRosser Indexed Interface NamedSum
 FiniteStages Monotonicity BoundNames Protocol.
Require Fresh RootMaps Transport.
Set Implicit Arguments.

Lemma expose rules X Y : named_steps rules X Y ->
 indexed X Y \/ exists D E, raw rules D E /\ indexed X D /\ indexed Y E.
Proof.
 intros [I|[L [R [D [E [A [B [C F]]]]]]]];auto.
 right. exists D,E. split;[exists L,R;auto|split;apply rename_index;auto].
Qed.
Lemma conceal rules X Y : raw rules X Y -> named_steps rules X Y.
Proof.
 intros [L [R [A B]]]. right. exists L,R,X,Y. split;auto. split;auto.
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
Lemma free_index m D E (P:free m D) (I:indexed D E) : free m E.
Proof.
 intros y a Y L. destruct (proj2 (proj1 (proj2 I)) y Y) as [x M].
 destruct (bisim_step (proj2 (proj2 I) x y M)) as [_ [_ [V _]]].
 exact (P x a (proj1 M) ltac:(congruence)).
Qed.
Lemma travel_index rules m D E : free m D -> indexed D E -> travel rules m D E.
Proof. intros P I. apply travel_link;[auto|eapply free_index;eauto|left;auto]. Qed.

Lemma keep_provides D E P (I:indexed D E) (H:provides E P) : provides D P.
Proof.
 destruct I as [[T _] [[J _] F]],H as [U V]. split.
 - intros x X. destruct (T _ X) as [y L]. destruct (U _ (proj1 (proj2 (bisim_step L)))) as [z Z].
   exists z;eapply bisim_trans;eauto.
 - intros x X. destruct (J _ X) as [y M]. destruct (V _ (proj1 (proj2 M))) as [z [A B]].
   exists z;split;[eapply mate_cat;eauto|eapply bisim_trans;[apply F;exact M|exact B]].
Qed.
Lemma keep_together D E K J P (I:indexed D E) (H:indexed K J) (U:together E J P) :
 together D K P.
Proof.
 destruct U as [A [B [C F]]]. split;[eapply keep_provides;eauto|].
 split;[eapply keep_provides;eauto|]. split.
 - intros x X. destruct (C _ X) as [[y T]|[y T]].
   + destruct (proj2 (proj1 I) _ (proj1 (bisim_step T))) as [z Z]. left;exists z;eapply bisim_trans;eauto.
   + destruct (proj2 (proj1 H) _ (proj1 (bisim_step T))) as [z Z]. right;exists z;eapply bisim_trans;eauto.
 - intros x X. destruct (F _ X) as [[y T]|[y T]].
   + destruct (proj2 (proj1 (proj2 I)) _ (proj1 T)) as [z Z]. left;exists z;eapply mate_cat;eauto.
   + destruct (proj2 (proj1 (proj2 H)) _ (proj1 T)) as [z Z]. right;exists z;eapply mate_cat;eauto.
Qed.
Lemma using_root D P Q x y (A:provides D P) (B:provides D Q) (M:mates D P x y) :
 exists z,mates P Q y z /\ bisim P Q y z.
Proof.
 destruct (proj2 A _ (proj1 M)) as [t [I U]],(proj2 B _ (proj1 M)) as [z [J V]].
 rewrite (mate_unique I M) in U. exists z;split.
 - exact (mate_cat (mate_rev M) J).
 - exact (bisim_trans (bisim_sym U) V).
Qed.
Lemma recover D K P Q (A:together D K P) (B:together D K Q) : provides P Q.
Proof.
 destruct A as [I [J [U V]]],B as [T [S _]]. split.
 - intros x X. destruct (U _ X) as [[y M]|[y M]].
   + destruct (proj1 T _ (proj1 (bisim_step M))) as [z Z]. exists z;exact (bisim_trans (bisim_sym M) Z).
   + destruct (proj1 S _ (proj1 (bisim_step M))) as [z Z]. exists z;exact (bisim_trans (bisim_sym M) Z).
 - intros x X. destruct (V _ X) as [[y M]|[y M]];[exact (using_root I T M)|exact (using_root J S M)].
Qed.
Lemma same_together D K P Q (A:together D K P) (B:together D K Q) : indexed P Q.
Proof.
 destruct (recover A B) as [U V], (recover B A) as [T S]. split.
 - split;auto. intros x X;destruct (T _ X);eauto using bisim_sym.
 - split.
   + split;intros x X;[destruct (V _ X) as [y [M _]]|destruct (S _ X) as [y [M _]]];eauto using mate_rev.
   + intros x y M. destruct (V _ (proj1 M)) as [z [I J]]. now rewrite (mate_unique M I).
Qed.
Lemma distinct_keep D E K (A:aligned D E) (I:distinct_roots D K) : distinct_roots E K.
Proof.
 intros x y X Y V. destruct (proj2 A _ X) as [z [Z [_ [N _]]]]. apply (I z y Z Y);congruence.
Qed.
Lemma distinct_swap D E : distinct_roots D E -> distinct_roots E D.
Proof. intros I x y X Y V;exact (I _ _ Y X (eq_sym V)). Qed.

Definition literal (D K P:named) :=
 beside D K P /\ (forall x,live D x -> name D x=name P x) /\
 (forall x,live K x -> name K x=name P x).
Lemma literal_flip D K P : literal D K P -> literal K D P.
Proof. intros [A [B C]];split;[apply beside_flip|];auto. Qed.
Lemma into_root (D K P:named) (A:literal D K P) x : rooted D x -> mates D P x x.
Proof.
 intros [X Y]. destruct (whole_left (proj1 A) _ X) as [L [_ [_ R]]].
 unfold mates,rooted. repeat split;auto;[lia|apply A;auto].
Qed.
Lemma from_root (D K P:named) (A:literal D K P) x :
 rooted P x -> mates D P x x \/ mates K P x x.
Proof.
 intros [X Y]. destruct (part_cases (proj1 A) _ X) as [I|I].
 - left;apply (into_root A);split;auto. rewrite (proj2 (proj2 (proj2 (whole_left (proj1 A) x I))));auto.
 - right;apply (into_root (literal_flip A));split;auto. rewrite (proj2 (proj2 (proj2 (whole_right (proj1 A) x I))));auto.
Qed.
Lemma literal_provides D K P (A:literal D K P) : provides D P.
Proof.
 split;intros x X;exists x;[|split;[apply (into_root A);auto|]];apply (copied_left (well D) (proj1 A));apply X.
Qed.
Lemma literal_sum D K P (A:literal D K P) : together D K P.
Proof.
 split;[exact (literal_provides A)|]. split;[exact (literal_provides (literal_flip A))|].
 split;intros x X.
 - destruct (part_cases (proj1 A) _ X) as [I|I].
   + left;exists x;exact (copied_left (well D) (proj1 A) _ I).
   + right;exists x;exact (copied_right (well K) (proj1 A) _ I).
 - destruct (from_root A X);eauto.
Qed.

Lemma build_literal D K (U:distinct_roots D K) (V:forall x,live D x -> ~live K x) :
 exists P,literal D K P.
Proof.
 destruct (combined_sum (well D) (well K) V) as [O W].
 set (N:=Fresh.choose D (name D) (name K)).
 assert (M:forall x,live D x -> name D x=N x) by (intros;unfold N;symmetry;apply Fresh.own;auto).
 assert (T:forall x,live K x -> name K x=N x).
 { intros x X;unfold N;symmetry;apply Fresh.other. intro L. apply (V _ L X). }
 assert (I:forall x,rooted (Fresh.combine D K) x -> rooted D x \/ rooted K x).
 { intros x [X Y]. destruct (part_cases W _ X) as [P|P];[left|right];split;auto.
   - rewrite (proj2 (proj2 (proj2 (whole_left W x P))));auto.
   - rewrite (proj2 (proj2 (proj2 (whole_right W x P))));auto. }
 assert (J:forall x y,rooted (Fresh.combine D K) x -> rooted (Fresh.combine D K) y ->
             N x=N y -> x=y).
 { intros x y X Y E. destruct (I _ X) as [A|A],(I _ Y) as [B|B].
   - apply (distinct D A B);now rewrite !M;try apply A;try apply B.
   - exfalso;apply (U x y A B). now rewrite M,T;try apply A;try apply B.
   - exfalso;apply (U y x B A). now rewrite M,T;try apply A;try apply B.
   - apply (distinct K A B);now rewrite !T;try apply A;try apply B. }
 exists (@Named (Fresh.combine D K) N O J);unfold literal;auto.
Qed.
Lemma choose_context (K:named) (zs:list nat) :
 exists J,indexed K J /\ forall x,In x zs -> ~ live J x.
Proof.
 destruct (Fresh.high zs) as [n H]. set (N:=fun x=>name K (x-n)).
 assert (R:forall x,rooted (Fresh.shift n K) x -> rooted K (x-n) /\ n<=x).
 { intros x [X Y]. apply in_map_iff in X as [u [<- U]]. split;[split;[|exact Y]|lia].
   replace (n+u-n) with u by lia;auto. }
 assert (T:forall x y, rooted (Fresh.shift n K) x -> rooted (Fresh.shift n K) y ->
    N x=N y -> x=y).
 { intros x y X Y E. destruct (R x X) as [A B],(R y Y) as [C D].
   pose proof (distinct K A C E);lia. }
 exists (@Named (Fresh.shift n K) N (Fresh.shift_ok n (well K)) T). split.
 - apply rename_index. exists (Nat.add n). split;[apply Fresh.shift_map|].
   intros x X. change (name K x=name K (n+x-n));f_equal;lia.
 - intros x X Y. apply in_map_iff in Y as [u [<- U]]. specialize (H _ X). lia.
Qed.
Lemma distinct_replace D E K (A:indexed E K) (U:distinct_roots D E) : distinct_roots D K.
Proof. apply distinct_swap;exact (distinct_keep (proj1 (proj2 A)) (distinct_swap U)). Qed.
Theorem sum_exists : can_sum.
Proof.
 intros D K U. destruct (choose_context K (verts D)) as [J [A B]].
 destruct (build_literal (distinct_replace A U) B) as [P M].
 exists P;exact (keep_together (named_refl D) A (literal_sum M)).
Qed.

Lemma provided_free m D P x y (A:free m D) (B:provides D P) (M:mates D P x y) a :
 label P y=inr a -> m a=false.
Proof.
 destruct (proj2 B _ (proj1 M)) as [z [T U]]. rewrite (mate_unique T M) in U.
 destruct (bisim_step U) as [_ [_ [L _]]]. intro;apply (A x a (proj1 M));congruence.
Qed.
Lemma sum_free m D K P (A:free m D) (B:free m K) (C:together D K P) : free m P.
Proof.
 intros x a X. destruct C as [U [V [_ T]]]. destruct (T _ X) as [[y Y]|[y Y]].
 - apply (provided_free A U Y).
 - apply (provided_free B V Y).
Qed.
Lemma lift_root D E K P Q (A:literal D K P) (B:literal E K Q)
 (U:forall x,rooted D x -> exists y,mates D E x y) x :
 rooted P x -> exists y,mates P Q x y /\ (mates D E x y \/ live K x /\ x=y).
Proof.
 intro X. destruct (from_root A X) as [M|M].
 - destruct (U _ (proj1 M)) as [y N]. exists y. split;[|auto].
   exact (mate_cat (mate_cat (mate_rev M) N) (into_root B (proj1 (proj2 N)))).
 - exists x. split;[exact (mate_cat (mate_rev M) (into_root (literal_flip B) (proj1 M)))|].
   right;split;[apply M|auto].
Qed.
Lemma empty_ext D E K P Q (A:literal D K P) (B:literal E K Q) (U:aligned D E) :
 extension D E (lift_empty P) (lift_empty Q) K P Q nilwire nilwire (RootMaps.transport D E).
Proof.
 assert (W:forall y,rooted E y -> exists x,mates E D y x).
 { intros y Y. destruct (proj2 U _ Y);eauto using mate_rev. }
 constructor.
 - apply well.
 - apply nil_ok;[apply A|apply well].
 - apply nil_ok;[apply B|apply well].
 - exact U.
 - exact (RootMaps.per_root U).
 - split;[intros;exact I|reflexivity].
 - reflexivity.
 - reflexivity.
 - split;intros x X;cbn [graph_of lift_empty] in X;apply (proj1 (nilrooted _ _)) in X.
   + destruct (lift_root A B (proj1 U) X) as [y [T _]]. exists y;apply lift_mates;auto.
   + destruct (lift_root B A W X) as [y [T _]]. exists y;apply lift_mates,mate_rev;auto.
 - intros x y M. apply (proj1 (lift_mates P Q x y)) in M.
   destruct (lift_root A B (proj1 U) (proj1 M)) as [z [T V]]. now rewrite (mate_unique M T).
Qed.
Lemma toll_intact A G (O:graph_ok A) (H:intact A G) a :
 toll A a=vsum (verts A) (fun x=>length (filter
    (fun y=>if tag_eq (label G y) (inr a) then true else false) (args G x))).
Proof.
 unfold toll,heads. rewrite Transport.sum_heads. apply vsum_ext.
 intros x X. destruct (H x X) as [_ [_ [T _]]]. unfold args in T|-*. rewrite <-T.
 f_equal. apply filter_ext_in. intros y Y.
 rewrite (proj1 (proj2 (H y (closed_args O _ _ X Y))));reflexivity.
Qed.
Lemma toll_add (D K P:named) (A:beside D K P) a : toll P a=toll D a+toll K a.
Proof.
 rewrite (toll_intact (well D) (whole_left A)),(toll_intact (well K) (whole_right A)).
 unfold toll,heads. rewrite Transport.sum_heads, <- (vsum_perm _ (proj1 A)),map_id,vsum_plus. reflexivity.
Qed.
Lemma toll_exact (D E:named) (M:exact_names D E) a : toll D a=toll E a.
Proof.
 destruct M as [[U V] _].
 assert (P:Permutation (verts D) (verts E)) by
  (apply NoDup_Permutation;[apply (once (well D))|apply (once (well E))|apply U]).
 assert (H:intact D E) by (intros x X;split;[apply U|apply V];auto).
 rewrite (toll_intact (well D) H). unfold toll,heads. rewrite Transport.sum_heads,(vsum_perm _ P). reflexivity.
Qed.
Lemma toll_relab (D:named) f a : exact_names D (relnamed f D) -> toll D a=toll (relnamed f D) a.
Proof. intro H;exact (toll_exact H a). Qed.
Lemma exact_nil P : exact_names P (lift_empty P).
Proof.
 split;[split;[intro x|intros x X]|reflexivity].
 - change (live P x <-> live (output P nilwire) x). rewrite output_live.
   split;[intro X;split;[exact X|reflexivity]|tauto].
 - split;[reflexivity|split;symmetry;[apply Matching.blank_args|apply nilroots]].
Qed.
Lemma exact_cat D E F (A:exact_names D E) (B:exact_names E F) : exact_names D F.
Proof.
 split;[exact (Product.data_trans (proj1 A) (proj1 B))|intro;rewrite (proj2 A),(proj2 B);auto].
Qed.

Lemma weak_raw rules (V:variants rules) m D E K (U:distinct_roots D K) (H:free m K)
 (A:free m D) (B:free m E) (R:raw rules D E)
 (M:forall a,m a=true -> toll D a=toll E a) :
 exists X Y,together D K X /\ together E K Y /\ travel rules m X Y.
Proof.
 destruct R as [L [R [T [C [G [G' [W [W' [eta I]]]]]]]]].
 destruct (choose_context K (verts G++verts G')) as [J [Z N]].
 destruct (freshened I (var_names J)) as [f [F [I' [D0 [E0 [L1 L2]]]]]].
 pose proof (rename_index (reindex_rename D0)) as D1.
 pose proof (rename_index (reindex_rename E0)) as E1.
 assert (P:forall x,live (relab f G) x -> ~live J x) by
   (intros;apply N;apply in_or_app;auto).
 assert (Q:forall x,live (relab f G') x -> ~live J x) by
   (intros;apply N;apply in_or_app;auto).
 assert (D2:forall x,live (relnamed f D) x -> ~live J x).
 { intros x X;apply P. rewrite (out1 I') in X. apply output_live in X;tauto. }
 assert (E2:forall x,live (relnamed f E) x -> ~live J x).
 { intros x X;apply Q. rewrite (out2 I') in X. apply output_live in X;tauto. }
 pose proof (distinct_keep (proj1 (proj2 D1)) (distinct_replace Z U)) as U1.
 destruct (build_literal U1 D2) as [X X1].
 destruct (build_literal (distinct_keep (residual I') U1) E2) as [Y Y1].
 pose proof (keep_together D1 Z (literal_sum X1)) as X2.
 pose proof (keep_together E1 Z (literal_sum Y1)) as Y2.
 pose proof (empty_ext X1 Y1 (residual I')) as O.
 assert (mode:modes (relnamed f D) (relnamed f E) (relab f C) J W nilwire nilwire).
 { left;split;[|split];intros x y u v X0 Y0 Z0 Z1;discriminate. }
 pose proof (typed (proj1 (proj1 (proj2 (proj2 (first_ok I')))))) as Ch1.
 pose proof (typed (proj1 (proj1 (proj2 (proj2 (second_ok I')))))) as Ch2.
 destruct (lemma87 I' O mode P Q (@avoids_fresh _ _ J Ch1 L1) (@avoids_fresh _ _ J Ch2 L2))
   as [X' [Y' [K' [S [T' [U' [V' [A1 [A2 [A3 A4]]]]]]]]]].
 pose proof (exact_cat (exact_nil X) A2) as XX.
 pose proof (exact_cat (exact_nil Y) A3) as YY.
 pose proof (sum_free A H X2) as X3. pose proof (sum_free B H Y2) as Y3.
 pose proof (rename_index (reindex_rename XX)) as XX'.
 pose proof (rename_index (reindex_rename YY)) as YY'.
 exists X,Y. split;[exact X2|split;[exact Y2|]].
 eapply travel_join;[exact (travel_index rules X3 XX')|].
 eapply travel_join;[|apply travel_reverse;exact (travel_index rules Y3 YY')].
 apply travel_link;[exact (free_index X3 XX')|exact (free_index Y3 YY')|].
 right. split.
 - exists (relnamed f L),(relnamed f R). split;[exact (V L R f T F)|].
   exists K',S,T',U',V',eta;auto.
 - intros a Z0. rewrite <- (toll_exact XX),<- (toll_exact YY).
   rewrite (@toll_add (relnamed f D) J X (proj1 X1)),(@toll_add (relnamed f E) J Y (proj1 Y1)).
   rewrite <- (toll_exact D0),<- (toll_exact E0), (M a Z0);reflexivity.
Qed.

Lemma link_aligned rules m D E : link rules m D E -> aligned D E.
Proof.
 intros [I|[[L [R [A [C [G [H [W [V [eta B]]]]]]]]] _]].
 - exact (proj1 (proj2 I)).
 - exact (residual B).
Qed.
Lemma weak_link rules (V:variants rules) m D E K P Q
 (H:free m K) (U:distinct_roots D K) (A:free m D) (B:free m E)
 (I:together D K P) (J:together E K Q) (L:link rules m D E) : travel rules m P Q.
Proof.
 destruct L as [T|[R S]].
 - exact (travel_index rules (sum_free A H I) (same_together I (keep_together T (named_refl K) J))).
 - destruct (weak_raw V U H A B R S) as [X [Y [X1 [Y1 F]]]].
   eapply travel_join;[exact (travel_index rules (sum_free A H I) (same_together I X1))|].
   eapply travel_join;[exact F|exact (travel_index rules (sum_free B H Y1) (same_together Y1 J))].
Qed.
Lemma distinct_back D E K (U:distinct_roots D K) (A:aligned E D) : distinct_roots E K.
Proof.
 intros x y X Y V. destruct (proj1 A _ X) as [z [_ [Z [N _]]]]. apply (U z y Z Y);congruence.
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
