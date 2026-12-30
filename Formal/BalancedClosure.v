(* Closing a path under a prescribed uniform product. The independently
   specified endpoint is recovered by uniqueness of all input targets
   and all context attachments, including inactive ones. *)
From Coq Require Import List Arith Bool Lia Permutation.
Require Import Wiring Sharing Sums ChurchRosser Indexed Interface Product ContextStage
 FiniteStages Monotonicity BoundNames Pair87 OperationTransport Step87 RootMaps
 Protocol Balance BalancedCharges BalancedBoard BalancedRoot BalancedPrepare BalancedLift.
Require Transport TermTransport.
Set Implicit Arguments.

Lemma same_board_output G (W V:board) (E:forall x,W x=V x) :
 same_data (output G W) (output G V).
Proof.
 assert (T:forall n x,trace n W x=trace n V x).
 { induction n;intro;[reflexivity|simpl;rewrite E;destruct (V x);auto]. rewrite IHn;auto. }
 assert (R:forall n x,follow n W x=follow n V x).
 { induction n;intro;[reflexivity|simpl;rewrite E;destruct (V x);auto]. }
 split.
 - intro;rewrite !wire_live,E;tauto.
 - intros x X. split;[reflexivity|split].
   + change (map (rho G W) (args G x)=map (rho G V) (args G x)). apply map_ext;apply R.
   + change (roots G x-load G W x=roots G x-load G V x). unfold load. f_equal;f_equal.
     apply filter_ext;intro u;unfold anc;rewrite T;auto.
Qed.
Lemma flip_paint n E J G W V (S:beside E J G) (O:graph_ok G)
 (K:forall x,live J x -> (W x=None <-> V x=None)) :
 beside E (paint n J W J) (paint n J V G).
Proof.
 intros. assert (U:forall x,live E x-> ~live J x).
 { exact (separate S O). }
 split;[apply S|]. split.
 - intros x X. destruct (proj1 (proj2 S) _ X) as [T Q].
   split;[rewrite paint_input;auto|exact Q].
 - intros x X. destruct (proj2 (proj2 S) _ X) as [T Q]. split;[|exact Q].
   rewrite !paint_ctx;[|auto|auto]. specialize (K _ X).
   destruct (W x),(V x);intuition congruence.
Qed.

Section Endpoint.
Context {D E X Y X' Y':named} {K G H J G0 H0 H':graph}
 {W V W0 V0 V':board} {eta mu k g h:nat->nat} {n:nat}.
Let G':=paint n J W0 G0.
Let J':=paint n J W0 J.
Variable O:extension D E X Y K G H W V eta.
Variable O':extension D E X' Y' J' G' H' W0 V' mu.
Variable U:uniform_pair D E W V.
Variable U':uniform_pair D E W0 V'.
Variable F:face D E.
Variable M:equimorphism K J k.
Variable A:moved D K G W D J G0 W0 (fun x=>x) k g.
Variable B:moved E K H V E J H0 V0 (fun x=>x) k h.
Variable I:along X X' g.

Lemma endpoint_K x (L:live K x) :
 (W0 (k x)=None <-> V0 (k x)=None) /\ V0 (k x)=V' (k x).
Proof.
 rewrite (attachment A _ L),(attachment B _ L).
 assert (Q:live J' (k x)) by exact (Transport.image M _ L).
 rewrite (proj2 (compat O') _ Q),(attachment A _ L),(proj2 (compat O) _ L).
 destruct (W x) eqn:J0;[|simpl;auto].
 pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (first_ok O))))) _ _ L J0) as R.
 simpl;rewrite (mate_unique (eta_mate O R) (eta_mate O' R));simpl;intuition discriminate.
 split;reflexivity.
Qed.
Lemma endpoint_E x (L:live E x) : V0 x=V' x.
Proof.
 pose proof (binding B x L) as T. change (V0 x=option_map k (V x)) in T. rewrite T.
 destruct (label E x) as [a|a] eqn:W1.
 - assert (Q:internal H x).
   { exists a;change (label H x=inl a). rewrite (proj2 (part_left (proj1 (second_ok O)) _ L));auto. }
   assert (Q':internal H' x).
   { exists a;change (label H' x=inl a). rewrite (proj2 (part_left (proj1 (second_ok O')) _ L));auto. }
   rewrite (internal_stays (typed (proj1 (proj1 (proj2 (proj2 (second_ok O)))))) Q),
     (internal_stays (typed (proj1 (proj1 (proj2 (proj2 (second_ok O')))))) Q');auto.
 - assert (R:occurs E a) by (exists x;auto).
   destruct (proj2 (proj1 (proj2 F) a) R) as [y [Y0 Y1]].
   rewrite <- (proj2 (proj2 (Monotonicity.uniform_options O U)) _ _ Y0 L ltac:(congruence)),
      <- (proj2 (proj2 (Monotonicity.uniform_options O' U')) _ _ Y0 L ltac:(congruence)).
   exact (eq_sym (binding A y Y0)).
Qed.
Lemma endpoint_board x : V0 x=V' x.
Proof.
 destruct (in_dec Nat.eq_dec x (verts E)) as [L|L];[apply endpoint_E;auto|].
 destruct (in_dec Nat.eq_dec x (verts J)) as [Y0|Y0].
 - destruct (TermTransport.preimage_live M _ Y0) as [u [D0 <-]]. apply (endpoint_K _ D0).
 - pose proof (new_valid B) as Q.
   assert (N:V0 x=None).
   { destruct (V0 x) eqn:E0;auto.
     destruct (part_cases (proj1 Q) _ (proj1 (typed (proj1 (proj1 (proj2 (proj2 Q)))) x E0)));contradiction. }
   rewrite N. destruct (V' x) eqn:E0;auto. pose proof (second_ok O') as Q'.
   destruct (part_cases (proj1 Q') _ (proj1 (typed (proj1 (proj1 (proj2 (proj2 Q')))) x E0))) as [D0|D0];
     [contradiction|exfalso;apply Y0;exact D0].
Qed.
Lemma endpoint_map (L:forall a,In a (var_names H0) -> a<n) :
 equimorphism Y Y' h.
Proof.
 pose proof (new_valid B) as Q.
 assert (T:same_targets E V0).
 { exact (@uniform_change E E E E V V V0 V0 (fun x=>x) (fun x=>x) k
       ltac:(split;[rewrite map_id;auto|intros;rewrite map_id;auto])
       ltac:(split;[rewrite map_id;auto|intros;rewrite map_id;auto])
       (binding B) (binding B) (proj1 (proj2 U))). }
 pose proof (@painted_board E J H0 V0 n Q T L) as Q0.
 assert (S:beside E J' (paint n J V0 H0)).
 { apply flip_paint;[apply Q|apply Q|].
   intros x Y0. destruct (TermTransport.preimage_live M _ Y0) as [u [D0 <-]]. apply (endpoint_K _ D0). }
 pose proof (sum_unique S (proj1 (second_ok O'))) as Z.
 destruct (change_order (proj1 (proj2 Q0)) (proj1 (proj2 (second_ok O'))) Z
    (proj1 (proj2 (proj2 Q0))) (proj1 (proj2 (proj2 (proj2 Q0))))) as [_ [_ E0]].
 rewrite (out2 O),(out2 O'). apply (equiv_data (new_output B)).
 - exact (data_trans (paint_output n J V0 H0) (data_trans E0 (same_board_output H' V0 V' endpoint_board))).
 - exact (board_output_ok Q).
 - exact (board_output_ok (second_ok O')).
Qed.
Lemma endpoint_rename (L:forall a,In a (var_names H0) -> a<n) : renaming Y Y'.
Proof.
 exists h. split;[apply endpoint_map;auto|]. intros y Y0.
 destruct (proj2 (residual O) _ Y0) as [x T].
 destruct (proj1 (residual O') _ (root_image (proj1 I) (proj1 T))) as [z Q].
 assert (P:pin D E J' (g x) (h y)).
 { destruct (inherited O T) as [N|[N <-]].
   - rewrite (part_input A _ (proj1 (proj1 N))),(part_input B _ (proj1 (proj1 (proj2 N)))).
     left;exact N.
   - rewrite (part_context A _ N),(part_context B _ N).
     right;split;[exact (Transport.image M _ N)|auto]. }
 pose proof (@pin_function D E J' (separate (proj1 (first_ok O')) (proj1 (proj2 (first_ok O'))))
    _ _ _ P (inherited O' Q)) as Z.
 rewrite Z,<- (proj1 (proj2 (proj2 Q))),<- (proj2 I _ (proj1 T)), (proj1 (proj2 (proj2 T)));auto.
Qed.
End Endpoint.

Lemma reflexive_along D : along D D (fun x=>x).
Proof. split;[split;[rewrite map_id;auto|intros;rewrite map_id;auto]|auto]. Qed.
Lemma path_interface rules u D E (B:balanced_rules rules) (A:path (direct rules u) D E) :
 face D E.
Proof.
 induction A;[apply face_self|]. exact (face_chain (proj1 (balanced_direct B H)) IHA).
Qed.
Theorem prescribed_product rules u D E X Y K G H W V eta
 (U:variants rules) (R:balanced_rules rules) (L:path (direct rules u) D E)
 (O:extension D E X Y K G H W V eta) (Q:uniform_pair D E W V) :
 exists X' Y',renaming X X' /\ renaming Y Y' /\ path (direct rules u) X' Y'.
Proof.
 destruct (lift_fresh_path U R L) as [l Lift].
 destruct (fresh_copy (ctx_ok O) (verts D++verts E++l)) as [J [k [C [M N]]]].
 assert (D0:forall x,live D x -> ~live J x) by (intros;apply N;rewrite !in_app_iff;auto).
 assert (E0:forall x,live E x -> ~live J x) by (intros;apply N;rewrite !in_app_iff;auto).
 destruct (move_board (reflexive_along D) M (ctx_ok O) C (first_ok O) D0) as (G0&W0&g&A).
 destruct (move_board (reflexive_along E) M (ctx_ok O) C (second_ok O) E0) as (H0&V0&h&B).
 pose proof (new_valid A) as P.
 pose proof (proj1 (move_uniform (reflexive_along D) (reflexive_along E) A B Q)) as U0.
 destruct (Fresh.high (var_names G0++var_names H0)) as [n N0].
 assert (Z:forall a,In a (var_names G0) -> a<n) by (intros;apply N0,in_or_app;auto).
 assert (Z':forall a,In a (var_names H0) -> a<n) by (intros;apply N0,in_or_app;auto).
 pose proof (@painted_board D J G0 W0 n P U0 Z) as P'.
 pose proof (@painted_clean D J G0 W0 n P Z) as T.
 pose proof (equiv_data (new_output A) (paint_output n J W0 G0)
    (board_output_ok P) (board_output_ok P')) as T0.
 rewrite <- (out1 O) in T0.
 destruct (transport_names X (board_output_ok P') T0) as (X'&X0&I).
 assert (L0:forall x,In x l -> ~live (paint n J W0 J) x).
 { intros x Z0;apply N;rewrite !in_app_iff;auto. }
 destruct (Lift _ _ W0 X' (@context_ok D J G0 W0 n P C) L0 P' U0 T X0)
   as (H'&V'&Y'&O'&Q'&D1).
 exists X',Y'. split;[exists g;exact I|]. split;[|exact D1].
 exact (@endpoint_rename D E X Y X' Y' K G H J G0 H0 H' W V W0 V0 V' eta _
    k g h n O O' Q Q' (path_interface R L) M A B I Z').
Qed.

Require Import NamedSum NamedWeakening.
Lemma rename_chain D E F (A:renaming D E) (B:renaming E F) : renaming D F.
Proof.
 destruct A as [i [I A]],B as [j [J B]]. exists (fun x=>j (i x)). split.
 - split.
   + rewrite <- map_map. eapply Permutation_trans;[apply Permutation_map;exact (proj1 I)|apply J].
   + intros x X. destruct (proj2 I x X) as [L [R H]].
     rewrite <-map_map,L,R,H. apply (proj2 J). exact (Transport.image I x X).
 - intros x X;rewrite (A _ X);apply B;exact (root_image I X).
Qed.
Theorem prescribed_sum rules u D E K X Y
 (U:variants rules) (R:balanced_rules rules) (L:path (direct rules u) D E)
 (A:literal D K X) (B:literal E K Y) :
 exists X' Y',renaming X X' /\ renaming Y Y' /\ path (direct rules u) X' Y'.
Proof.
 pose proof (empty_ext A B (proj1 (path_interface R L))) as O.
 assert (T:uniform_pair D E nilwire nilwire).
 { split;[|split];intros x y a b X0 Y0 H Z;discriminate. }
 destruct (prescribed_product U R L O T) as (X'&Y'&I&J&H).
 exists X',Y';split;[exact (rename_chain (nilrename X) I)|].
 split;[exact (rename_chain (nilrename Y) J)|auto].
Qed.
