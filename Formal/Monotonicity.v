(* Lemma 87 of Drag Rewriting, with one fresh representative for
   the outer context. No additional restriction on feedback. *)
From Coq Require Import List Arith Lia Permutation.
Require Import Wiring Sharing Sums Product CoherentStages ContextStage Indexed Interface
 Residual FiniteStages StageSide.
Set Implicit Arguments.

(* Only active origins are constrained by uniformity. Fullness and
   compatibility then extend agreement to inactive ones. *)
Definition uniform_pair D E (W V:board) :=
 same_targets D W /\ same_targets E V /\
 (forall x y u v, live D x -> live E y -> label D x=label E y ->
     W x=Some u -> V y=Some v -> u=v).
Definition distinct_active K (W:board) :=
 forall x y, live K x -> live K y -> label K x=label K y ->
   dead W x -> dead W y -> x=y.
Definition same_survivors C (B W V:board) :=
 forall x u v, live C x -> B x=None -> W x=Some u -> V x=Some v -> u=v.
Definition modes D E C K B W V :=
 uniform_pair D E W V \/ (distinct_active K W /\ same_survivors C B W V).
Definition cross_agree D E (W V:board) :=
 forall x y, live D x -> live E y -> label D x=label E y -> W x=V y.
Definition consistent D E W V :=
 uniform_on D W /\ uniform_on E V /\ cross_agree D E W V.
Lemma held D C G W (P:board_ok D C G W) (U:same_targets D W) : uniform_on D W.
Proof.
 intros x y X Y L.
 destruct (whole_left (proj1 P) _ X) as [X1 [A _]],(whole_left (proj1 P) _ Y) as [Y1 [B _]].
 pose proof (proj1 (proj1 (proj2 (proj2 (proj2 P)))) _ _ X1 Y1 ltac:(congruence)) as I.
 unfold keep,Wiring.keep in I. destruct (W x) eqn:Z,(W y) eqn:T;try congruence.
 f_equal;exact (U x y _ _ X Y L Z T).
Qed.
Lemma inactive D E P Q C G H W V eta (A:extension D E P Q C G H W V eta)
 x y (X:live D x) (Y:live E y) (L:label D x=label E y) :
 W x=None <-> V y=None.
Proof.
 destruct (whole_left (proj1 (first_ok A)) _ X) as [X1 [A1 _]],
          (whole_left (proj1 (second_ok A)) _ Y) as [Y1 [B1 _]].
 destruct (label D x) as [a|b] eqn:M.
 - assert (L1:internal G x) by (exists a;exact (eq_sym A1)).
   assert (L2:internal H y) by (exists a;rewrite L;exact (eq_sym B1)).
   split;intro.
   + eapply internal_stays;[exact (typed (proj1 (proj1 (proj2 (proj2 (second_ok A))))))|auto].
   + eapply internal_stays;[exact (typed (proj1 (proj1 (proj2 (proj2 (first_ok A))))))|auto].
 - pose proof (proj1 (compat A) x y b X Y M (eq_sym L)) as K.
   destruct (W x),(V y);simpl in K;intuition discriminate.
Qed.
Lemma uniform_options D E P Q C G H W V eta (A:extension D E P Q C G H W V eta)
 (U:uniform_pair D E W V) : consistent D E W V.
Proof.
 destruct U as [I [J K]]. split;[exact (held (first_ok A) I)|].
 split;[exact (held (second_ok A) J)|]. intros x y X Y L.
 pose proof (inactive A x y X Y L).
 destruct (W x) eqn:Z,(V y) eqn:T;try tauto;try solve [intuition congruence].
 f_equal. exact (K x y _ _ X Y L Z T).
Qed.
Lemma uniform_held D E W V (R:consistent D E W V) : uniform_pair D E W V.
Proof.
 destruct R as [A [B K]]. split;[|split];intros x y u v X Y L Z T.
 - specialize (A _ _ X Y L);congruence.
 - specialize (B _ _ X Y L);congruence.
 - specialize (K _ _ X Y L);congruence.
Qed.

Lemma propagate_options (L R D E:named) C G G' B B' W V U U' (r:nat->nat)
 (A:board_ok L C G B) (A':board_ok R C G' B')
 (left:graph_of D=output G B) (right:graph_of E=output G' B')
 (P:cross_agree L R B B') (Q:cross_agree D E W V)
 (m:forall x,live L x -> U x=option_map r (join B W x))
 (n:forall x,live R x -> U' x=option_map r (join B' V x)) :
 cross_agree L R U U'.
Proof.
 intros x y X Y I. rewrite m,n;auto. unfold join.
 pose proof (P _ _ X Y I) as F. rewrite <- F. destruct (B x) eqn:H;auto.
 destruct (@surviving_in L D G C B A left x X H) as [DX DK].
 destruct (@surviving_in R E G' C B' A' right y Y (eq_sym F)) as [EX EK].
 now rewrite (Q _ _ DX EX ltac:(congruence)).
Qed.
Lemma preserve_uniform (L R D E:named) C G G' B B' W V U U' (r:nat->nat)
 (A:board_ok L C G B) (A':board_ok R C G' B')
 (left:graph_of D=output G B) (right:graph_of E=output G' B')
 (P:consistent L R B B') (Q:consistent D E W V)
 (m:forall x,live L x -> U x=option_map r (join B W x))
 (n:forall x,live R x -> U' x=option_map r (join B' V x)) :
 uniform_pair L R U U'.
Proof.
 destruct P as [P1 [P2 P3]],Q as [Q1 [Q2 Q3]]. apply uniform_held.
 split;[exact (@propagate_options L L D D C G G B B W W U U r A A left left P1 Q1 m m)|].
 split;[exact (@propagate_options R R E E C G' G' B' B' V V U' U' r A' A' right right P2 Q2 n n)|].
 exact (@propagate_options L R D E C G G' B B' W V U U' r A A' left right P3 Q3 m n).
Qed.

(* The two restrictions to the inner and outer contexts agree pointwise. *)
Section Labels.
Context {L R D E X Y:named} {C G G' K J J':graph} {B B' W V:board}
 {eta mu:nat->nat}.
Variable inner : extension L R D E C G G' B B' eta.
Variable outer : extension D E X Y K J J' W V mu.
Variable mode : modes D E C K B W V.
Lemma survive_C x (Z:live C x) : B x=None -> B' x=None.
Proof. intro N. rewrite (proj2 (compat inner) x Z),N;auto. Qed.
Lemma agree_C x (Z:live C x) (N:B x=None) : W x=V x.
Proof.
 destruct (whole_right (proj1 (first_ok inner)) x Z) as [P [T _]],
   (whole_right (proj1 (second_ok inner)) x Z) as [Q [T' _]].
 assert (A:live D x) by (rewrite (out1 inner);apply wire_live;auto).
 assert (A':live E x) by (rewrite (out2 inner);apply wire_live;auto using survive_C).
 assert (R1:label D x=label E x).
 { rewrite (out1 inner),(out2 inner). change (label G x=label G' x). congruence. }
 destruct mode as [H|[_ H]].
 - exact (proj2 (proj2 (uniform_options outer H)) _ _ A A' R1).
 - pose proof (inactive outer x x A A' R1).
   destruct (W x) eqn:T1,(V x) eqn:T2;try solve [intuition congruence].
   f_equal. exact (H x _ _ Z N T1 T2).
Qed.
Lemma target_C z y (Z:live K z) (M:W z=Some y) :
 (live C y <-> live C (mu y)) /\ (live C y -> mu y=y).
Proof.
 pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (first_ok outer))))) _ _ Z M) as Y1.
 destruct (inherited inner (eta_mate outer Y1)) as [A|[D0 K0]];[|rewrite <- K0;tauto].
 destruct A as [[A _] [[A' _] _]].
 pose proof (separate (proj1 (first_ok inner)) (proj1 (proj2 (first_ok inner))) _ A).
 pose proof (separate (proj1 (second_ok inner)) (proj1 (proj2 (second_ok inner))) _ A').
 tauto.
Qed.
Theorem same_restriction :
 forall x,context_board C K B W x=context_board C K B' V x.
Proof.
 eapply common_context_board;[|exact agree_C|apply (proj2 (compat outer))|exact target_C].
 intros x Z. unfold keep,Wiring.keep. rewrite (proj2 (compat inner) x Z).
 destruct (B x);auto.
Qed.
End Labels.

Section StageCompatibility.
Context {L R D E X Y:named} {C G G' K J J' Z S T:graph} {B B' W V U U':board}
 {eta mu:nat->nat}.
Let H:=context_board C K B W.
Let F:=output Z H.
Variable inner : extension L R D E C G G' B B' eta.
Variable outer : extension D E X Y K J J' W V mu.
Variable mode : modes D E C K B W V.
Variable z: graph_ok Z.
Variable CK: beside C K Z.
Variable A: staged L C K B W Z H X S U.
Variable A': staged R C K B' V Z H Y T U'.
Let I := first_ok inner.
Let O := first_ok outer.
Let O' := second_ok outer.
Let cp := intact_core (whole_right (proj1 I)).
Let cq := intact_core (whole_right (proj1 (second_ok inner))).
Let cs := intact_core (whole_left CK).
Let ks := intact_core (whole_right CK).
Let dt := intact_core (whole_left (proj1 O)).
Let et := intact_core (whole_right (proj1 O)).
Let bi := proj1 (proj1 (proj2 (proj2 (proj2 I)))).
Let bo := proj1 (proj1 (proj2 (proj2 (proj2 O)))).
Let w := typed (proj1 (proj1 (proj2 (proj2 O)))).
Let h := proj1 (common_valid A).
Lemma comparisons :
 preserved Z H (bisim C C) /\
 (forall x y u v a,live D x -> live E y -> label D x=inr a -> label E y=inr a ->
    W x=Some u -> V y=Some v -> bisim F F (resolve Z H u) (resolve Z H v)).
Proof.
 assert (P:component (output G B) J) by (rewrite <- (out1 inner);exact dt).
 assert (Z0:forall x,live C x->H x=(if keep B x then W x else None)) by
   (intros;apply context_from_C;auto).
 pose proof mode as M. destruct M as [M|[M N]].
 - split.
   + assert (D0:same_targets (output G B) W) by (rewrite <- (out1 inner);apply M).
     exact (lemma87_uniform_stages cp cs P bi bo h Z0 z D0).
   + intros x y u v a X0 Y0 L1 L2 P1 P2.
     assert (Q:u=v) by (exact (proj2 (proj2 M) _ _ _ _ X0 Y0 ltac:(congruence) P1 P2)).
     subst v. apply (bisim_refl (output_ok z (common_valid A))).
     apply rho_in;[exact h|].
     apply (whole_right CK u (proj1 (proj2 (proj2 (proj2 (proj2 O)))) _ _ X0 P1)).
 - assert (K1:forall x,live K x -> ~live C x) by
      (intros x X1 X2;exact (separate CK z x X2 X1)).
   pose proof (@context_from_E C K B W K1) as K2.
   assert (T1:compatible_right (output G B) (output G' B') K W V mu).
   { rewrite <- (out1 inner),<- (out2 inner). exact (compat outer). }
   destruct (@lemma87_second_stages C K G G' Z J B B' W V H cp cq cs ks P et
       bi bo (survive_C inner) h w Z0 K2 (agree_C inner outer mode) M mu T1 (ctx_ok inner)) as [C0 K0].
   split;auto. intros x y u v a X0 Y0 L1 L2 P1 P2.
   apply K0. pose proof (proj1 (compat outer) x y a X0 Y0 L1 L2) as B0.
   rewrite P1,P2 in B0. exact B0.
Qed.
Theorem residual_compatibility : compatible_right L R F U U' eta.
Proof.
 split.
 - destruct comparisons as [C0 K0].
   exact (@final_binding L R D E X Y C G G' K J J' F B B' W V U U'
     eta mu (resolve Z H) inner outer (stage_bind A) (stage_bind A') C0 K0).
 - apply (@final_attachment L R D E X Y C G G' K J J' F B B' W V U U' eta mu inner outer).
   intros z0 X0. pose proof (proj1 (proj1 (wire_live _ _ _) X0)) as Z1.
   destruct (part_cases CK _ Z1) as [C1|K1].
   + left. split;auto. split; [exact (stage_from_C A z0 X0 C1)|exact (stage_from_C A' z0 X0 C1)].
   + right. destruct (stage_from_K A z0 X0 K1),(stage_from_K A' z0 X0 K1);auto.
Qed.
End StageCompatibility.

(* Output lists can be enumerated differently. Keep vertex identifiers,
   including the identifiers of all residual root fibres. *)
Definition exact_names (P Q:named) :=
 same_data P Q /\ forall x, name P x=name Q x.
Lemma root_reindex G H (S:same_data G H) x : rooted G x <-> rooted H x.
Proof.
 split;intros [X Z].
 - split;[apply S;auto|]. rewrite <- (proj2 (proj2 (proj2 S _ X)));auto.
 - pose proof (proj2 (proj1 S _ ) X) as R. split;auto. rewrite (proj2 (proj2 (proj2 S _ R)));auto.
Qed.
Lemma enumerate (P:named) G (g:graph_ok G) (E:same_data P G) :
 exists Q:named,graph_of Q=G /\ exact_names P Q.
Proof.
 assert (N:forall x y, rooted G x -> rooted G y -> name P x=name P y -> x=y).
 { intros x y X Y. apply (distinct P);apply (proj2 (root_reindex E _));auto. }
 exists (@Named G (name P) g N). split; [reflexivity|]. split;[exact E|reflexivity].
Qed.
Lemma reindex_names P Q X Y (A:exact_names P X) (B:exact_names Q Y) x y :
 mates P Q x y <-> mates X Y x y.
Proof.
 destruct A as [A A1],B as [B B1]. unfold mates.
 rewrite A1,B1, <- (root_reindex A x), <- (root_reindex B y).
 split;intros [U [V [K T]]];repeat split;try apply U;try apply V;auto.
 - rewrite <- (proj2 (proj2 (proj2 A _ (proj1 U)))),<- (proj2 (proj2 (proj2 B _ (proj1 V))));auto.
 - rewrite (proj2 (proj2 (proj2 A _ (proj1 U)))),(proj2 (proj2 (proj2 B _ (proj1 V))));auto.
Qed.
Lemma reindex_aligned P Q X Y (A:exact_names P X) (B:exact_names Q Y) :
 aligned P Q -> aligned X Y.
Proof.
 intros [K T]. split.
 - intros x U. destruct (K x (proj2 (root_reindex (proj1 A) x) U)) as [y M].
   exists y. apply (proj1 (reindex_names A B _ _));auto.
 - intros y V. destruct (T y (proj2 (root_reindex (proj1 B) y) V)) as [x M].
   exists x. apply (proj1 (reindex_names A B _ _));auto.
Qed.
Lemma reindex_rename P X : exact_names P X -> renaming P X.
Proof.
 intros [A B]. exists (fun x=>x). split;[|auto]. split.
 - rewrite map_id. apply NoDup_Permutation;[exact (once (well P))|exact (once (well X))|apply A].
 - intros x U. rewrite map_id. specialize (proj2 A _ U) as L;tauto.
Qed.

Section Compose.
Context {L R D E X Y:named} {C G G' K J J':graph} {B B' W V:board}
 {eta mu:nat->nat}.
Variable inner : extension L R D E C G G' B B' eta.
Variable outer : extension D E X Y K J J' W V mu.
Variable mode : modes D E C K B W V.
Variable left_fresh : forall x,live G x -> ~ live K x.
Variable right_fresh : forall x,live G' x -> ~ live K x.
Variable left_labels : fresh_for G B K.
Variable right_labels : fresh_for G' B' K.

Let H:=context_board C K B W.
Lemma stage_choices :
 exists Z S T U U',graph_ok Z /\ beside C K Z /\
    staged L C K B W Z H X S U /\ staged R C K B' V Z H Y T U'.
Proof.
 assert (N:forall x,live C x -> ~live K x).
 { intros x X0. apply left_fresh. apply (whole_right (proj1 (first_ok inner)) _ X0). }
 destruct (combined_sum (ctx_ok inner) (ctx_ok outer) N) as [z CK].
 pose proof (first_ok outer) as A. pose proof (second_ok outer) as A'.
 rewrite (out1 inner) in A. rewrite (out2 inner) in A'.
 destruct (@choose_stage L C K G J (Fresh.combine C K) B W H (well L) (ctx_ok inner)
   (ctx_ok outer) z (first_ok inner) A CK left_fresh left_labels (fun _=>eq_refl))
   as [S [U U0]].
 destruct (@choose_stage R C K G' J' (Fresh.combine C K) B' V H (well R) (ctx_ok inner)
   (ctx_ok outer) z (second_ok inner) A' CK right_fresh right_labels
   (same_restriction inner outer mode)) as [T [U' U1]].
 exists (Fresh.combine C K), S,T,U,U'. rewrite (out1 outer),(out2 outer);auto.
Qed.

Lemma carry_residual X' Y' F S U (A:exact_names X X') (A':exact_names Y Y')
 (Out:graph_of X'=output S U) (Z:beside L F S) x y :
 mates X' Y' x y -> mates L R x y \/ live F x /\ x=y.
Proof.
 intro M. assert (X0:live S x).
 { destruct M as [[M _] _]. rewrite Out in M. apply wire_live in M;tauto. }
 pose proof (proj2 (reindex_names A A' x y) M) as N.
 destruct (inherited outer N) as [R0|[K0 Y0]].
 - destruct (inherited inner R0) as [L1|[C0 Y0]];auto.
   right;split;auto. destruct (part_cases Z _ X0) as [W0|W0];auto.
   exfalso. exact (separate (proj1 (first_ok inner)) (proj1 (proj2 (first_ok inner))) x W0 C0).
 - right;split;auto. destruct (part_cases Z _ X0) as [W0|W0];auto.
   exfalso. exact (left_fresh x (proj1 (whole_left (proj1 (first_ok inner)) _ W0)) K0).
Qed.

Theorem lemma87 :
 exists X' Y' F S T U U',
   extension L R X' Y' F S T U U' eta /\
   exact_names X X' /\ exact_names Y Y' /\
   (uniform_pair L R B B' -> uniform_pair D E W V -> uniform_pair L R U U').
Proof.
 destruct stage_choices as [Z [S [T [U [U' [z [CK [A A']]]]]]]].
 pose proof (StageSide.residual_ok A) as C1. pose proof (StageSide.residual_ok A') as C2.
 destruct (enumerate X (output_ok (proj1 (proj2 C1)) (proj1 (proj2 (proj2 C1)))) (stage_result A))
   as [X' [O1 M1]].
 destruct (enumerate Y (output_ok (proj1 (proj2 C2)) (proj1 (proj2 (proj2 C2)))) (stage_result A'))
   as [Y' [O2 M2]].
 exists X',Y',(output Z H),S,T,U,U'. split.
 - constructor.
   + exact (output_ok z (common_valid A)).
   + exact C1.
   + exact C2.
   + exact (paired inner).
   + exact (eta_mate inner).
   + exact (residual_compatibility inner outer mode z CK A A').
   + exact O1.
   + exact O2.
   + exact (reindex_aligned M1 M2 (residual outer)).
   + exact (carry_residual M1 M2 O1 (proj1 C1)).
 - split;[exact M1|]. split;[exact M2|].
   intros P Q. exact (@preserve_uniform L R D E C G G' B B' W V U U' (resolve Z H)
      (first_ok inner) (second_ok inner) (out1 inner) (out2 inner)
      (uniform_options inner P) (uniform_options outer Q) (stage_bind A) (stage_bind A')).
Qed.
End Compose.
