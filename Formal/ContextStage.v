(* Lemma 87, the comparisons after first staging the common context
   board. This part does not assume global coherence of that subboard. *)
From Coq Require Import List Arith Bool.
Require Import Wiring Sharing Sums Product.
Import ListNotations.
Set Implicit Arguments.

Definition paired (R:relation) (s t:option nat) :=
 match s,t with
 | None,None => True
 | Some x,Some y => R x y
 | _,_ => False
 end.
Definition synchronized (R:relation) (H:board) :=
 forall x y, R x y -> paired R (H x) (H y).

Lemma follow_pairs R H (K:synchronized R H) n x y :
 R x y -> R (follow n H x) (follow n H y).
Proof.
 revert x y. induction n;intros x y P;simpl;auto.
 specialize (K x y P). destruct (H x),(H y);simpl in *;auto;contradiction.
Qed.
Definition preserved S H (R:relation) :=
 forall x y,R x y ->
  bisim (output S H) (output S H) (resolve S H x) (resolve S H y).
Theorem sync_preserves S H R (h:chain_ok S H) (A:simulation S S R)
 (K:synchronized R H) : preserved S H R.
Proof.
 set (T:=fun x y=>R x y /\ live (output S H) x /\ live (output S H) y).
 assert (I:forall x y,R x y -> T (resolve S H x) (resolve S H y)).
 { intros x y P. destruct (A x y P) as [X [Y _]].
   split;[exact (follow_pairs K (limit S) x y P)|]. split;apply rho_in;auto. }
 intros x y P. exists T. split;[|auto].
 intros u v [Q [U V]]. destruct (A u v Q) as [_ [_ [L B]]].
 split;[exact U|]. split;[exact V|]. split;[exact L|].
 eapply all_map; [apply I|exact B].
Qed.
Lemma component_sim D S (P:component D S) : simulation S S (bisim D D).
Proof.
 intros x y J. destruct (bisim_step J) as [X [Y [L B]]].
 destruct (P x X) as [U [I M]],(P y Y) as [V [K N]].
 rewrite <- M,<- N,<- I,<- K. auto.
Qed.
Lemma sim_or S R T (P:simulation S S R) (Q:simulation S S T) :
 simulation S S (fun x y=>R x y \/ T x y).
Proof.
 intros x y [J|J].
 - destruct (P x y J) as [U [V [L B]]]. repeat split;auto.
   eapply all_mono;[|exact B];auto.
 - destruct (Q x y J) as [U [V [L B]]]. repeat split;auto.
   eapply all_mono;[|exact B];auto.
Qed.
Lemma diag_sim S (s:graph_ok S) : simulation S S (fun x y=>live S x /\ x=y).
Proof.
 intros x y [X ->]. repeat split;auto. apply all_diagonal.
 intros z Z. split;auto;eapply closed_args;eauto.
Qed.

Definition uniform_on C (H:board) :=
 forall x y,live C x -> live C y -> label C x=label C y -> H x=H y.
Definition paired_on C E (H:board) :=
 forall x y,live C x -> live C y -> label C x=label C y ->
 paired (bisim E E) (H x) (H y).

Theorem lemma87_uniform C S H (s:graph_ok S) (P:component C S)
 (h:chain_ok S H) (U:uniform_on C H) : preserved S H (bisim C C).
Proof.
 pose proof (sim_or (component_sim P) (diag_sim s)) as A.
 assert (D:forall x, live S x -> paired (fun x y=>bisim C C x y \/ live S x /\ x=y)
                                        (H x) (H x)).
 { intros x X. destruct (H x) eqn:M; simpl;auto.
   right. split;auto. exact (proj2 (proj2 (typed h x M))). }
 assert (K:synchronized (fun x y=>bisim C C x y \/ live S x /\ x=y) H).
 { intros x y [B|[X ->]];[|apply D;auto].
   destruct (bisim_step B) as [X [Y [L _]]].
   rewrite (U x y X Y L). apply D. exact (proj1 (P y Y)). }
 intros x y B. exact (sync_preserves h A K x y (or_introl B)).
Qed.
Theorem lemma87_paired C E S H (P:component C S) (Q:component E S)
 (h:chain_ok S H) (U:paired_on C E H) (V:paired_on E C H) :
 preserved S H (bisim C C) /\ preserved S H (bisim E E).
Proof.
 pose proof (sim_or (component_sim P) (component_sim Q)) as A.
 assert (K:synchronized (fun x y=>bisim C C x y \/ bisim E E x y) H).
 { intros x y [B|B]; destruct (bisim_step B) as [X [Y [L _]]].
   - specialize (U x y X Y L). destruct (H x),(H y);simpl in *;auto.
   - specialize (V x y X Y L). destruct (H x),(H y);simpl in *;auto. }
 split;intros x y B;apply (sync_preserves h A K);auto.
Qed.

(* B,B' are the inner boards. W,V are the outer boards. Each inner
   context vertex surviving on the left survives on the right.
   H restricts W on C and keeps just the E attachments back to C. *)
Section TwoStages.
Variables C E P Q S T : graph.
Variables B B' W V H : board.
Let D := output P B.
Let D' := output Q B'.
Hypotheses (CP:component C P) (CQ:component C Q)
 (CS:component C S) (ES:component E S)
 (DT:component D T) (ET:component E T)
 (bi:full P B) (bo:full T W)
 (survive:forall x,live C x -> B x=None -> B' x=None)
 (h:chain_ok S H) (w:legal T W)
 (on_C:forall x,live C x -> H x=if keep B x then W x else None)
 (on_E:forall x y,live E x -> H x=Some y -> W x=Some y /\ live C y).

Lemma inner_same x y (X:live C x) (Y:live C y) (L:label C x=label C y) :
 keep B x=keep B y.
Proof.
 destruct (CP x X) as [A [I _]],(CP y Y) as [A' [J _]].
 apply bi;auto;congruence.
Qed.
Lemma survives_both x (X:live C x) (K:keep B x=true) :
 live D x /\ live D' x /\ label D x=label C x /\ label D' x=label C x.
Proof.
 destruct (CP x X) as [A [I _]],(CQ x X) as [A' [J _]].
 split;[apply output_live;auto|]. split.
 - apply output_live. split;auto. apply Sharing.keep_iff,survive;auto.
   now apply Sharing.keep_iff.
 - split;[exact (eq_sym I)|exact (eq_sym J)].
Qed.

(* Uniformity is needed only for active origins. *)
Definition same_targets D (W:board) :=
 forall x y t u,live D x -> live D y -> label D x=label D y ->
 W x=Some t -> W y=Some u -> t=u.
Lemma uniform_restriction (U:same_targets D W) : uniform_on C H.
Proof.
 intros x y X Y L. rewrite (on_C x X),(on_C y Y).
 pose proof (inner_same x y X Y L) as J.
 destruct (keep B x) eqn:K;rewrite <- J;[|auto].
 destruct (CP x X) as [A [I _]],(CP y Y) as [A' [I' _]].
 assert (X':live D x) by (apply output_live;auto).
 assert (Y':live D y) by (apply output_live;auto).
 assert (M:label D x=label D y) by (change (label P x=label P y);congruence).
 destruct (DT _ X') as [X0 [J1 _]],(DT _ Y') as [Y0 [J2 _]].
 pose proof (bo _ _ X0 Y0 ltac:(congruence)) as Z.
 unfold keep,Wiring.keep in Z. destruct (W x) eqn:R,(W y) eqn:R';try congruence.
 f_equal. exact (U x y n n0 X' Y' M R R').
Qed.
Theorem lemma87_uniform_stages (s:graph_ok S) (U:same_targets D W) :
 preserved S H (bisim C C).
Proof. exact (lemma87_uniform s CS h (uniform_restriction U)). Qed.

Hypotheses (same_C:forall x,live C x -> B x=None -> W x=V x)
 (distinct_E:forall x y,live E x -> live E y -> label E x=label E y ->
 dead W x -> dead W y -> x=y).
Variable mu:nat->nat.
Hypothesis outer_pair : compatible_right D D' E W V mu.

Lemma outer_choice x y (X:live D x) (Y:live D' y) (L:label D x=label D' y)
 (Z:W y=V y) (R:live D y) (A:label D y=label D' y) :
 paired (bisim E E) (W x) (W y).
Proof.
 destruct (DT _ X) as [X0 [K _]],(DT _ R) as [Y0 [M _]].
 pose proof (bo _ _ X0 Y0 ltac:(congruence)) as J.
 destruct (W x) eqn:F.
 - destruct (proj1 (proj2 (w F))) as [a L0].
   assert (K1:label D x=inr a) by (rewrite K;exact L0).
   pose proof (proj1 outer_pair x y a X Y K1 ltac:(congruence)) as U.
   rewrite F,<- Z in U. destruct (W y);exact U.
 - unfold keep,Wiring.keep in J. rewrite F in J. destruct (W y);simpl;congruence || auto.
Qed.
Lemma paired_C : paired_on C E H.
Proof.
 intros x y X Y L. rewrite (on_C x X),(on_C y Y).
 pose proof (inner_same x y X Y L) as J.
 destruct (keep B x) eqn:K;rewrite <- J;[|exact I].
 destruct (survives_both x X K) as [A [_ [M _]]].
 destruct (survives_both y Y (eq_sym J)) as [R [D0 [N Z]]].
 apply outer_choice;auto;try congruence.
 apply same_C;auto. apply Sharing.keep_iff;auto.
Qed.

Lemma paired_E (c:graph_ok C) : paired_on E C H.
Proof.
 intros x y X Y L.
 destruct (ET x X) as [X0 [K _]],(ET y Y) as [Y0 [M _]].
 pose proof (bo _ _ X0 Y0 ltac:(congruence)) as J.
 assert (N:dead W x -> dead W y -> x=y) by (apply distinct_E;auto).
 destruct (keep W x) eqn:F.
 - apply Sharing.keep_iff in F. symmetry in J. apply Sharing.keep_iff in J.
   destruct (H x) eqn:P1.
   + destruct (on_E X P1);congruence.
   + destruct (H y) eqn:Q1.
     * destruct (on_E Y Q1);congruence.
     * exact I.
 - symmetry in J. apply Wiring.keep_iff in F,J.
   specialize (N F J). subst y. destruct (H x) eqn:P1.
   + apply (bisim_refl c). exact (proj2 (on_E X P1)).
   + exact I.
Qed.
Theorem lemma87_second_stages (c:graph_ok C) :
 preserved S H (bisim C C) /\ preserved S H (bisim E E).
Proof. exact (lemma87_paired CS ES h paired_C (paired_E c)). Qed.
End TwoStages.

(* Rebinding to a pair of initially bisimilar targets can now be
   transported through the staged context. *)
Lemma transport_target C S H x y (M:preserved S H (bisim C C))
 (B:extends_choice C x y) :
 extends_choice (output S H) (option_map (resolve S H) x) (option_map (resolve S H) y).
Proof. destruct x,y; simpl in *;auto. Qed.
Theorem transport_bindings L R C S H (B V:board) eta
 (M:preserved S H (bisim C C)) (K:compatible_right L R C B V eta) :
 forall x y a,live L x -> live R y -> label L x=inr a -> label R y=inr a ->
 extends_choice (output S H)
    (option_map (resolve S H) (B x)) (option_map (resolve S H) (V y)).
Proof. intros. apply (transport_target _ _ M). apply (proj1 K x y a);auto. Qed.

Definition toward C (t:option nat) :=
 match t with Some y=>if has C y then Some y else None |None=>None end.
Definition context_board C E (B W:board) : board :=
 fun x => if has C x then (if keep B x then W x else None)
          else if has E x then toward C (W x) else None.
Lemma context_from_C C E B W x : live C x ->
 context_board C E B W x=(if keep B x then W x else None).
Proof. intro X. unfold context_board. now rewrite (proj2 (has_iff C x) X). Qed.
Lemma context_from_E C E B W (A:forall x,live E x -> ~live C x) x y :
 live E x -> context_board C E B W x=Some y -> W x=Some y /\ live C y.
Proof.
 intro X. unfold context_board. rewrite (proj2 (has_iff E x) X).
 destruct (has C x) eqn:Y;[apply has_iff in Y;contradiction (A x X)|].
 unfold toward. destruct (W x) as [t|];[|discriminate].
 destruct (has C t) eqn:M;[|discriminate].
 intro K. inversion K;subst. apply has_iff in M;auto.
Qed.
(* The residual map respects membership in C on attachment targets and
   fixes the targets there. No condition on its values elsewhere. *)
Theorem common_context_board C E (B B' W V:board) (mu:nat->nat)
 (K:forall x,live C x -> keep B x=keep B' x)
 (U:forall x,live C x -> B x=None -> W x=V x)
 (J:forall x,live E x -> V x=option_map mu (W x))
 (F:forall x y,live E x -> W x=Some y ->
     (live C y <-> live C (mu y)) /\ (live C y -> mu y=y)) :
 forall x, context_board C E B W x=context_board C E B' V x.
Proof.
 intro x. unfold context_board. destruct (has C x) eqn:X.
 - apply has_iff in X. rewrite <- (K x X).
   destruct (keep B x) eqn:Y;auto. apply U;auto. now apply Sharing.keep_iff.
 - destruct (has E x) eqn:Y;auto. apply has_iff in Y.
   rewrite (J x Y). destruct (W x) eqn:Z;[|reflexivity].
   destruct (F x n Y Z) as [M N]. simpl.
   destruct (has C n) eqn:L.
   + rewrite (N (proj1 (has_iff _ _) L)),L. reflexivity.
   + destruct (has C (mu n)) eqn:R;auto.
     apply has_iff in R. apply M in R. apply has_iff in R. congruence.
Qed.
