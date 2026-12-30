(* Monotonicity of occurrence-based rewrites. Here a root map is a
   list of ordered pairs. Index i of the list identifies one root on
   either side. The same final list is preserved under restaging. *)
From Coq Require Import List Arith Bool Permutation Lia.
Require Import Wiring Sharing Sums Product CoherentStages ContextStage Indexed Interface
 FiniteStages StageSide Monotonicity BlockLoads.
Import ListNotations.
Set Implicit Arguments.

Definition mult (a:pairs) : matrix := fun v w=>count_occ pair_eq a (v,w).
Definition val G x := if has G x then roots G x else 0.
Definition numbering G xs := forall x,count_occ Nat.eq_dec xs x=val G x.
Definition positions D E (a:pairs) :=
 numbering D (map fst a) /\ numbering E (map snd a).

Lemma val_live G x : 0<val G x -> live G x.
Proof. unfold val. destruct (has G x) eqn:I;[apply has_iff in I;auto|lia]. Qed.
Lemma locations D E a (N:positions D E a) : on_graphs D E (mult a).
Proof.
 intros v w M. apply (proj2 (count_occ_In pair_eq _ _)) in M.
 destruct N as [N N']. split;apply val_live.
 - rewrite <- N. apply (proj1 (count_occ_In Nat.eq_dec _ _)).
   exact (in_map fst _ _ M).
 - rewrite <- N'. apply (proj1 (count_occ_In Nat.eq_dec _ _)).
   exact (in_map snd _ _ M).
Qed.
Lemma val_data X Y x (D:same_data X Y) : val X x=val Y x.
Proof.
 unfold val. assert (M:has X x=has Y x).
 { apply equal_booleans;rewrite !has_iff;apply D. }
 rewrite <- M. destruct (has X x) eqn:T;auto. apply has_iff in T.
 exact (proj2 (proj2 (proj2 D x T))).
Qed.
Lemma positions_transfer X Y D E a (A:same_data X D) (B:same_data Y E)
 (M:positions X Y a) : positions D E a.
Proof.
 destruct M as [M N]. split;intro x;[rewrite M;apply val_data,A|rewrite N;apply val_data,B].
Qed.

Record operation L R C G G' B V a : Prop := {
 left_good : graph_ok L;
 right_good : graph_ok R;
 common_good : graph_ok C;
 pos : positions L R a;
 left_board : board_ok L C G B;
 right_board : board_ok R C G' V;
 choices : forall x y t,live L x -> live R y -> label L x=inr t ->
     label R y=inr t -> extends_choice C (B x) (V y);
 routing : in_blocks C B V (mult a);
 costs : budgets C G G' B V (mult a)
}.
Record residual C G G' B V a b : Prop := {
 identified : positions (output G B) (output G' V) b;
 trace_back : descends C (mult a) (mult b);
 retain_counts : preserved_blocks C G G' B V (mult a) (mult b)
}.

Lemma coordinated L R C G G' B V a (O:operation L R C G G' B V a)
 x y (X:live L x) (Y:live R y) (L1:label L x=label R y) :
 B x=None <-> V y=None.
Proof.
 pose proof (left_board O) as I. pose proof (right_board O) as I'.
 destruct (whole_left (proj1 I) _ X) as [X1 [A1 _]],
          (whole_left (proj1 I') _ Y) as [Y1 [B1 _]].
 destruct (label L x) as [f|t] eqn:M.
 - assert (T:internal G x) by (exists f;exact (eq_sym A1)).
   assert (T':internal G' y) by (exists f;rewrite L1;exact (eq_sym B1)).
   split;intro.
   + eapply internal_stays;[exact (typed (proj1 (proj1 (proj2 (proj2 I')))))|auto].
   + eapply internal_stays;[exact (typed (proj1 (proj1 (proj2 (proj2 I)))))|auto].
 - pose proof (choices O x y X Y M (eq_sym L1)) as K.
   destruct (B x),(V y);simpl in K;intuition discriminate.
Qed.
Lemma consistent_pair L R C G G' B V a (O:operation L R C G G' B V a)
 (A:uniform_pair L R B V) : consistent L R B V.
Proof.
 destruct A as [U [U' T]].
 split;[apply (held (left_board O) U)|]. split;[apply (held (right_board O) U')|].
 intros x y X Y E. pose proof (coordinated O x y X Y E).
 destruct (B x) eqn:I,(V y) eqn:J;try tauto;try solve [intuition congruence].
 f_equal;exact (T x y _ _ X Y E I J).
Qed.
Lemma after_wiring L C G B x (I:board_ok L C G B) (X:live L x) (N:B x=None) :
 live (output G B) x /\ label (output G B) x=label L x.
Proof.
 destruct (whole_left (proj1 I) _ X) as [P [Q _]]. split;[apply wire_live;auto|].
 exact (eq_sym Q).
Qed.
Lemma move_agreement L R C G G' B V W Y (U U':board) (f:nat->nat)
 (I:board_ok L C G B) (I':board_ok R C G' V)
 (P:cross_agree L R B V) (Q:cross_agree (output G B) (output G' V) W Y)
 (A:forall x,live L x -> U x=option_map f (join B W x))
 (A':forall y,live R y -> U' y=option_map f (join V Y y)) :
 cross_agree L R U U'.
Proof.
 intros x y X Y0 Z. rewrite A,A';auto. unfold join.
 pose proof (P x y X Y0 Z) as T. rewrite <- T.
 destruct (B x) as [z|] eqn:M;auto.
 destruct (after_wiring x I X M) as [X1 P1],(after_wiring y I' Y0 (eq_sym T)) as [Y1 Q1].
 rewrite (Q x y X1 Y1 ltac:(congruence));auto.
Qed.

Section Stage.
Context {L R C K G G' J J':graph} {B V W Y:board} {a b:pairs}.
Let D:=output G B.
Let E:=output G' V.
Hypothesis inner:operation L R C G G' B V a.
Hypothesis names:residual C G G' B V a b.
Hypothesis outer:operation D E K J J' W Y b.
Hypothesis mode:modes D E C K B W Y.
Let H:=context_board C K B W.
Let I:=left_board inner.
Let I':=right_board inner.
Let O:=left_board outer.
Let O':=right_board outer.
Let cp:=intact_core (whole_right (proj1 I)).
Let cq:=intact_core (whole_right (proj1 I')).
Lemma same_domain x (X:live C x) : B x=None -> V x=None.
Proof. pose proof (routing inner x X). destruct (B x),(V x);intuition congruence. Qed.
Lemma same_choice x (X:live C x) (N:B x=None) : W x=Y x.
Proof.
 destruct (@survives_both C G G' B V cp cq same_domain x X (proj2 (Sharing.keep_iff _ _) N))
    as [A [A' [L1 L2]]].
 assert (R1:label D x=label E x) by (unfold D,E;congruence).
 destruct mode as [M|[_ M]].
 - exact (proj2 (proj2 (consistent_pair outer M)) _ _ A A' R1).
 - pose proof (coordinated outer x x A A' R1).
   destruct (W x) eqn:T1,(Y x) eqn:T2;try solve [intuition congruence].
   f_equal. exact (M x _ _ X N T1 T2).
Qed.
Lemma same_subboard x : H x=context_board C K V Y x.
Proof.
 unfold H,context_board. destruct (has C x) eqn:T.
 - apply has_iff in T. pose proof (routing inner x T).
   unfold keep,Wiring.keep. destruct (B x) eqn:A,(V x);try contradiction;auto.
   apply same_choice;auto.
 - destruct (has K x) eqn:N;auto. apply has_iff in N.
   pose proof (routing outer x N) as F.
   destruct (W x) as [v|],(Y x) as [u|];try contradiction;auto.
   destruct (@trace_back _ _ _ _ _ _ _ names v u F) as [P|[P ->]];auto.
   destruct (@locations _ _ _ (pos inner) v u P) as [A A'].
   unfold toward. destruct (has C v) eqn:K1,(has C u) eqn:K2;auto.
   all: try (apply has_iff in K1;contradiction (never_pattern v I A K1)).
   all: apply has_iff in K2;contradiction (never_pattern u I' A' K2).
Qed.


Let bi:=proj1 (proj1 (proj2 (proj2 (proj2 I)))).
Let bo:=proj1 (proj1 (proj2 (proj2 (proj2 O)))).
Let dt:=intact_core (whole_left (proj1 O)).
Let et:=intact_core (whole_right (proj1 O)).
Lemma paired_inner : paired_on C K H.
Proof.
 intros x y X X' L1.
 unfold H. rewrite (@context_from_C C K B W x X),(@context_from_C C K B W y X').
 pose proof (@inner_same C G B cp bi x y X X' L1) as M.
 destruct (keep B x) eqn:N;rewrite <- M;[|exact Logic.I].
 destruct (@survives_both C G G' B V cp cq same_domain x X N) as [X0 [_ [L2 _]]].
 destruct (@survives_both C G G' B V cp cq same_domain y X' (eq_sym M)) as [_ [Y0 [_ L3]]].
 rewrite (@same_choice y X' (proj1 (Sharing.keep_iff _ _) (eq_sym M))).
 destruct (label C x) as [f|t] eqn:Z.
 - assert (NX:internal J x).
   { exists f. change (label J x=inl f). rewrite <- (proj1 (proj2 (dt _ X0)));exact L2. }
   assert (NY:internal J' y).
   { exists f. change (label J' y=inl f).
     rewrite <- (proj1 (proj2 (whole_left (proj1 O') _ Y0)));exact (eq_trans L3 (eq_sym L1)). }
   rewrite (internal_stays (typed (proj1 (proj1 (proj2 (proj2 O))))) NX),
           (internal_stays (typed (proj1 (proj1 (proj2 (proj2 O'))))) NY).
   exact Logic.I.
 - pose proof (choices outer x y X0 Y0 L2 (eq_trans L3 (eq_sym L1))) as F1.
   destruct (W x),(Y y);exact F1.
Qed.
Context {Z:graph}.
Hypothesis z:graph_ok Z.
Hypothesis CK:beside C K Z.
Hypothesis h:valid Z H.
Let F:=output Z H.
Lemma comparisons :
 preserved Z H (bisim C C) /\
 (forall x y u v t,live D x -> live E y -> label D x=inr t -> label E y=inr t ->
    W x=Some u -> Y y=Some v -> bisim F F (resolve Z H u) (resolve Z H v)).
Proof.
 pose proof (intact_core (whole_left CK)) as cs.
 pose proof (intact_core (whole_right CK)) as ks.
 destruct mode as [M|[M _]].
 - split.
   + exact (lemma87_uniform_stages cp cs dt bi bo (proj1 h)
                  (fun x X=>@context_from_C C K B W x X) z (proj1 M)).
   + intros x y u v t X0 Y0 L1 L2 P1 P2.
     assert (Q:u=v) by (exact (proj2 (proj2 M) _ _ _ _ X0 Y0 ltac:(congruence) P1 P2)).
     subst v. apply (bisim_refl (output_ok z h)). apply rho_in;[exact (proj1 h)|].
     apply (whole_right CK u (proj1 (proj2 (proj2 (proj2 (proj2 O)))) _ _ X0 P1)).
 - assert (K1:forall x,live K x -> ~live C x) by
      (intros x X1 X2;exact (separate CK z x X2 X1)).
   pose proof (@context_from_E C K B W K1) as K2.
   pose proof (@paired_E C K J W H et bo K2 M (common_good inner)) as P2.
   destruct (lemma87_paired cs ks (proj1 h) paired_inner P2) as [C0 K0].
   split;auto. intros x y u v t X0 Y0 L1 L2 A1 A2.
   apply K0. pose proof (choices outer x y X0 Y0 L1 L2) as B0.
   rewrite A1,A2 in B0. exact B0.
Qed.
Lemma final_choices S T U U' (A:staged L C K B W Z H (output J W) S U)
 (A':staged R C K V Y Z H (output J' Y) T U') x y t (X:live L x) (Y1:live R y)
 (P:label L x=inr t) (Q:label R y=inr t) :
 extends_choice F (U x) (U' y).
Proof.
 destruct comparisons as [old new].
 rewrite (stage_bind A x X),(stage_bind A' y Y1).
 pose proof (choices inner x y X Y1 P Q) as M.
 unfold join.
 destruct (B x) as [u|] eqn:J1,(V y) as [v|] eqn:J2;simpl in M|-*;try contradiction.
 - now apply old.
 - destruct (after_wiring x I X J1) as [D0 L1].
   destruct (after_wiring y I' Y1 J2) as [E0 L2].
   rewrite P in L1;rewrite Q in L2.
   pose proof (choices outer x y D0 E0 L1 L2) as N.
   destruct (W x) as [u|] eqn:T1,(Y y) as [v|] eqn:T2;simpl in N|-*;try contradiction;auto.
   eapply new;eauto.
Qed.
Lemma final_uniform S T U U' (A:staged L C K B W Z H (output J W) S U)
 (A':staged R C K V Y Z H (output J' Y) T U')
 (P:uniform_pair L R B V) (Q:uniform_pair D E W Y) : uniform_pair L R U U'.
Proof.
 destruct (consistent_pair inner P) as [P1 [P2 P3]].
 destruct (consistent_pair outer Q) as [Q1 [Q2 Q3]]. apply uniform_held.
 split;[exact (@move_agreement L L C G G B B W W U U (resolve Z H) I I P1 Q1 (stage_bind A) (stage_bind A))|].
 split;[exact (@move_agreement R R C G' G' V V Y Y U' U' (resolve Z H) I' I' P2 Q2 (stage_bind A') (stage_bind A'))|].
 exact (@move_agreement L R C G G' B V W Y U U' (resolve Z H) I I' P3 Q3 (stage_bind A) (stage_bind A')).
Qed.
End Stage.

(* Use the usual fresh representatives for products. We do not assume
   the outer product has a residual map. If it has one, the identical
   list p records its occurrence pairs on the two restaged products. *)
Theorem lemma87_occurrences L R C K G G' J J' B V W Y a b
 (inner:operation L R C G G' B V a)
 (N:residual C G G' B V a b)
 (outer:operation (output G B) (output G' V) K J J' W Y b)
 (M:modes (output G B) (output G' V) C K B W Y)
 (sep:forall x,live G x -> ~live K x)
 (sep':forall x,live G' x -> ~live K x)
 (fr:fresh_for G B K) (fr':fresh_for G' V K) :
 exists F T T' U U',
 operation L R F T T' U U' a /\
 same_data (output J W) (output T U) /\ same_data (output J' Y) (output T' U') /\
 (uniform_pair L R B V -> uniform_pair (output G B) (output G' V) W Y ->
    uniform_pair L R U U') /\
 (forall p, residual K J J' W Y b p -> residual F T T' U U' a p).
Proof.
 pose proof (left_board inner) as I. pose proof (right_board inner) as I'.
 pose proof (left_board outer) as O. pose proof (right_board outer) as O'.
 pose proof (common_good outer) as k.
 assert (sep0:forall x,live C x -> ~live K x).
 { intros x X;apply sep;apply (whole_right (proj1 I) _ X). }
 destruct (combined_sum (common_good inner) k sep0) as [z CK].
 destruct (combined_sum (proj1 (proj2 I)) k sep) as [s GK].
 destruct (combined_sum (proj1 (proj2 I')) k sep') as [s' GK'].
 pose proof (same_subboard inner N outer M) as E.
 pose (H:=context_board C K B W).
 assert (P:layer L C K G J (Fresh.combine G K) (Fresh.combine C K) B W H)
   by (constructor;auto;exact (left_good inner)).
 assert (Q:layer R C K G' J' (Fresh.combine G' K) (Fresh.combine C K) V Y H)
   by (constructor;auto;exact (right_good inner)).
 pose proof (stage_side (left_good inner) k z s I O CK GK fr (context_wires P)) as A.
 pose proof (stage_side (right_good inner) k z s' I' O' CK GK' fr' (context_wires Q)) as A'.
 pose proof (locations (pos inner)) as m.
 exists (output (Fresh.combine C K) H),(output (Fresh.combine G K) H),
   (output (Fresh.combine G' K) H),(restage (Fresh.combine G K) H B W),
   (restage (Fresh.combine G' K) H V Y).
 split.
 - constructor.
   + exact (left_good inner).
   + exact (right_good inner).
   + exact (output_ok z (common_valid A)).
   + exact (pos inner).
   + exact (StageSide.residual_ok A).
   + exact (StageSide.residual_ok A').
   + exact (final_choices inner outer M z CK (common_valid A) A A').
   + exact (staged_attaches P Q (routing inner) (routing outer) (trace_back N)).
   + exact (staged_budgets P Q m (routing inner) (routing outer)
               (costs inner) (costs outer) (trace_back N) (retain_counts N)).
 - split;[exact (stage_result A)|]. split;[exact (stage_result A')|].
   split;[exact (final_uniform inner outer A A')|]. intros p N1.
   constructor.
   + exact (positions_transfer (stage_result A) (stage_result A') (identified N1)).
   + exact (staged_traces P (trace_back N) (trace_back N1) (locations (identified N1)) fr).
   + exact (staged_residues P Q m (retain_counts N) (trace_back N1) (retain_counts N1)).
Qed.
