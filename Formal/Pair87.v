(* The unindexed form of the staging argument. The outer operation
   need not admit any residual map. The inner operation must have one. *)
From Coq Require Import List Arith Lia Permutation.
Require Import Wiring Sharing Sums Product CoherentStages ContextStage Indexed Interface
 Residual FiniteStages StageSide Monotonicity.
Set Implicit Arguments.


Record operation (D E:named) C G H W V eta : Prop := {
 op_context : graph_ok C;
 op_left : board_ok D C G W;
 op_right : board_ok E C H V;
 op_align : aligned D E;
 op_map : forall x,rooted D x -> mates D E x (eta x);
 op_compat : compatible_right D E C W V eta
}.
Definition traces D E C X Y := aligned X Y /\
 (forall x y,mates X Y x y -> mates D E x y \/ live C x /\ x=y).
Lemma drop_residual D E X Y C G J W V mu (A:extension D E X Y C G J W V mu) :
 operation D E C G J W V mu.
Proof. destruct A;constructor;auto. Qed.
Lemma pick_residual D E X Y C G J W V mu (A:operation D E C G J W V mu)
 (O:graph_of X=output G W) (O':graph_of Y=output J V) (R:traces D E C X Y) :
 extension D E X Y C G J W V mu.
Proof. destruct A,R;constructor;auto. Qed.

Lemma inactive D E C G H W V eta (A:operation D E C G H W V eta)
 x y (X:live D x) (Y:live E y) (L:label D x=label E y) :
 W x=None <-> V y=None.
Proof.
 destruct (whole_left (proj1 (op_left A)) _ X) as [X1 [A1 _]],
          (whole_left (proj1 (op_right A)) _ Y) as [Y1 [B1 _]].
 destruct (label D x) as [a|b] eqn:M.
 - assert (L1:internal G x) by (exists a;exact (eq_sym A1)).
   assert (L2:internal H y) by (exists a;rewrite L;exact (eq_sym B1)).
   split;intro.
   + eapply internal_stays;[exact (typed (proj1 (proj1 (proj2 (proj2 (op_right A))))))|auto].
   + eapply internal_stays;[exact (typed (proj1 (proj1 (proj2 (proj2 (op_left A))))))|auto].
 - pose proof (proj1 (op_compat A) x y b X Y M (eq_sym L)) as K.
   destruct (W x),(V y);simpl in K;intuition discriminate.
Qed.
Lemma uniform_options D E C G H W V eta (A:operation D E C G H W V eta)
 (U:uniform_pair D E W V) : consistent D E W V.
Proof.
 destruct U as [I [J K]]. split;[exact (held (op_left A) I)|].
 split;[exact (held (op_right A) J)|]. intros x y X Y L.
 pose proof (inactive A x y X Y L).
 destruct (W x) eqn:Z,(V y) eqn:T;try tauto;try solve [intuition congruence].
 f_equal. exact (K x y _ _ X Y L Z T).
Qed.
Section Stages.
Context {L R D E:named} {C G G' K J J' F S T:graph}
 {B B' W W' U V:board} {eta mu r:nat->nat}.
Variable I : extension L R D E C G G' B B' eta.
Variable O : operation D E K J J' W W' mu.
(* An old binding is followed through H. A new one is present only
   where the old binding was undefined. *)
Hypothesis UL : forall x,live L x ->
 U x=option_map r (match B x with Some z=>Some z | None=>W x end).
Hypothesis VR : forall y,live R y ->
 V y=option_map r (match B' y with Some z=>Some z | None=>W' y end).
Hypothesis old : forall x y,bisim C C x y -> bisim F F (r x) (r y).
Hypothesis new : forall x y u v a,live D x -> live E y ->
 label D x=inr a -> label E y=inr a -> W x=Some u -> W' y=Some v ->
 bisim F F (r u) (r v).
Lemma final_binding x y a : live L x -> live R y ->
 label L x=inr a -> label R y=inr a -> extends_choice F (U x) (V y).
Proof.
 intros X Y A Z. rewrite (UL x X),(VR y Y).
 pose proof (proj1 (compat I) x y a X Y A Z) as M.
 destruct (B x) as [u|] eqn:H, (B' y) as [v|] eqn:H';simpl in M|-*;try contradiction.
 - now apply old.
 - destruct (@surviving_in L D G C B (first_ok I) (out1 I) x X H) as [XL L1].
   destruct (@surviving_in R E G' C B' (second_ok I) (out2 I) y Y H') as [YR R1].
   rewrite A in L1;rewrite Z in R1.
   pose proof (proj1 (op_compat O) x y a XL YR L1 R1) as N.
   destruct (W x) as [u|] eqn:T1,(W' y) as [v|] eqn:T2;simpl in N|-*;try contradiction;auto.
   eapply new;eauto.
Qed.
(* A surviving context origin attaches either by an old C-wire,
   or by a K-wire to the input. Other wires have been staged away. *)
Hypothesis orig : forall z, live F z ->
 (live C z /\ U z=B z /\ V z=B' z) \/
 (live K z /\ U z=W z /\ V z=W' z /\ forall x,W z=Some x -> live L x).
Lemma final_attachment z : live F z -> V z=option_map eta (U z).
Proof.
 intro Z. destruct (orig z Z) as [[A [H K1]]|[A [H [K1 X]]]].
 - rewrite H,K1. apply (proj2 (compat I));auto.
 - rewrite H,K1,(proj2 (op_compat O) z A).
   destruct (W z) as [x|] eqn:T1;auto.
   pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (op_left O))))) z x A T1) as Y.
   destruct (inherited I (op_map O Y)) as [M|[M _]].
   + simpl;f_equal. eapply mate_unique;[exact M|apply (eta_mate I);apply M].
   + exfalso. eapply (separate (proj1 (first_ok I)) (proj1 (proj2 (first_ok I))) x);eauto.
Qed.
End Stages.
(* The two restrictions to the inner and outer contexts agree pointwise. *)
Section Labels.
Context {L R D E:named} {C G G' K J J':graph} {B B' W V:board}
 {eta mu:nat->nat}.
Variable inner : extension L R D E C G G' B B' eta.
Variable outer : operation D E K J J' W V mu.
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
 pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (op_left outer))))) _ _ Z M) as Y1.
 destruct (inherited inner (op_map outer Y1)) as [A|[D0 K0]];[|rewrite <- K0;tauto].
 destruct A as [[A _] [[A' _] _]].
 pose proof (separate (proj1 (first_ok inner)) (proj1 (proj2 (first_ok inner))) _ A).
 pose proof (separate (proj1 (second_ok inner)) (proj1 (proj2 (second_ok inner))) _ A').
 tauto.
Qed.
Theorem same_restriction :
 forall x,context_board C K B W x=context_board C K B' V x.
Proof.
 eapply common_context_board;[|exact agree_C|apply (proj2 (op_compat outer))|exact target_C].
 intros x Z. unfold keep,Wiring.keep. rewrite (proj2 (compat inner) x Z).
 destruct (B x);auto.
Qed.
End Labels.

Section StageCompatibility.
Context {L R D E:named} {C G G' K J J' Z S T:graph} {B B' W V U U':board}
 {eta mu:nat->nat}.
Let H:=context_board C K B W.
Let F:=output Z H.
Variable inner : extension L R D E C G G' B B' eta.
Variable outer : operation D E K J J' W V mu.
Variable mode : modes D E C K B W V.
Variable z: graph_ok Z.
Variable CK: beside C K Z.
Variable A: staged L C K B W Z H (output J W) S U.
Variable A': staged R C K B' V Z H (output J' V) T U'.
Let I := first_ok inner.
Let O := op_left outer.
Let O' := op_right outer.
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
   { rewrite <- (out1 inner),<- (out2 inner). exact (op_compat outer). }
   destruct (@lemma87_second_stages C K G G' Z J B B' W V H cp cq cs ks P et
       bi bo (survive_C inner) h w Z0 K2 (agree_C inner outer mode) M mu T1 (ctx_ok inner)) as [C0 K0].
   split;auto. intros x y u v a X0 Y0 L1 L2 P1 P2.
   apply K0. pose proof (proj1 (op_compat outer) x y a X0 Y0 L1 L2) as B0.
   rewrite P1,P2 in B0. exact B0.
Qed.
Theorem residual_compatibility : compatible_right L R F U U' eta.
Proof.
 split.
 - destruct comparisons as [C0 K0].
   exact (@final_binding L R D E C G G' K J J' F B B' W V U U'
     eta mu (resolve Z H) inner outer (stage_bind A) (stage_bind A') C0 K0).
 - apply (@final_attachment L R D E C G G' K J J' F B B' W V U U' eta mu inner outer).
   intros z0 X0. pose proof (proj1 (proj1 (wire_live _ _ _) X0)) as Z1.
   destruct (part_cases CK _ Z1) as [C1|K1].
   + left. split;auto. split; [exact (stage_from_C A z0 X0 C1)|exact (stage_from_C A' z0 X0 C1)].
   + right. destruct (stage_from_K A z0 X0 K1),(stage_from_K A' z0 X0 K1);auto.
Qed.
End StageCompatibility.

Section Compose.
Context {L R D E:named} {C G G' K J J':graph} {B B' W V:board}
 {eta mu:nat->nat}.
Variable inner : extension L R D E C G G' B B' eta.
Variable outer : operation D E K J J' W V mu.
Variable mode : modes D E C K B W V.
Variable left_fresh : forall x,live G x -> ~ live K x.
Variable right_fresh : forall x,live G' x -> ~ live K x.
Variable left_labels : fresh_for G B K.
Variable right_labels : fresh_for G' B' K.

Let H:=context_board C K B W.
Lemma stage_choices :
 exists Z S T U U',graph_ok Z /\ beside C K Z /\
    staged L C K B W Z H (output J W) S U /\ staged R C K B' V Z H (output J' V) T U'.
Proof.
 assert (N:forall x,live C x -> ~live K x).
 { intros x X0. apply left_fresh. apply (whole_right (proj1 (first_ok inner)) _ X0). }
 destruct (combined_sum (ctx_ok inner) (op_context outer) N) as [z CK].
 pose proof (op_left outer) as A. pose proof (op_right outer) as A'.
 rewrite (out1 inner) in A. rewrite (out2 inner) in A'.
 destruct (@choose_stage L C K G J (Fresh.combine C K) B W H (well L) (ctx_ok inner)
   (op_context outer) z (first_ok inner) A CK left_fresh left_labels (fun _=>eq_refl))
   as [S [U U0]].
 destruct (@choose_stage R C K G' J' (Fresh.combine C K) B' V H (well R) (ctx_ok inner)
   (op_context outer) z (second_ok inner) A' CK right_fresh right_labels
   (same_restriction inner outer mode)) as [T [U' U1]].
 exists (Fresh.combine C K), S,T,U,U'. auto.
Qed.


Theorem stage_unindexed :
 exists F S T U U',operation L R F S T U U' eta /\
   same_data (output J W) (output S U) /\ same_data (output J' V) (output T U') /\
   (uniform_pair L R B B' -> uniform_pair D E W V -> uniform_pair L R U U') /\
   (forall x y, live (output S U) x -> (mates D E x y \/ live K x /\ x=y) ->
      mates L R x y \/ live F x /\ x=y).
Proof.
 destruct stage_choices as [Z [S [T [U [U' [z [CK [A A']]]]]]]].
 pose proof (StageSide.residual_ok A) as C1. pose proof (StageSide.residual_ok A') as C2.
 exists (output Z H),S,T,U,U'. split.
 - constructor.
   + exact (output_ok z (common_valid A)).
   + exact C1.
   + exact C2.
   + exact (paired inner).
   + exact (eta_mate inner).
   + exact (residual_compatibility inner outer mode z CK A A').
 - split;[exact (stage_result A)|]. split;[exact (stage_result A')|]. split.
   + intros P Q. exact (@preserve_uniform L R D E C G G' B B' W V U U' (resolve Z H)
      (first_ok inner) (second_ok inner) (out1 inner) (out2 inner)
      (Monotonicity.uniform_options inner P) (uniform_options outer Q) (stage_bind A) (stage_bind A')).
   + intros x y X0 M. apply wire_live in X0 as [X0 _].
     destruct M as [R0|[K0 Y0]].
     * destruct (inherited inner R0) as [L1|[C0 Y0]];auto.
       right;split;auto. destruct (part_cases (proj1 C1) _ X0) as [W0|W0];auto.
       exfalso. exact (separate (proj1 (first_ok inner)) (proj1 (proj2 (first_ok inner))) x W0 C0).
     * right;split;auto. destruct (part_cases (proj1 C1) _ X0) as [W0|W0];auto.
       exfalso. exact (left_fresh x (proj1 (whole_left (proj1 (first_ok inner)) _ W0)) K0).
Qed.
End Compose.
