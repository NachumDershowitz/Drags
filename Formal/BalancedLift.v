(* Transport along derivations, Section 7. Work with direct residual
   steps, not the union with arbitrary sharing links. The Boolean
   selects whether uniformity is required of the inner witnesses. *)
From Coq Require Import List Arith Bool Lia Permutation.
Require Import Wiring Sharing Sums ChurchRosser Indexed Interface Product ContextStage
 FiniteStages Monotonicity BoundNames Pair87 OperationTransport Step87 RootMaps
 Protocol Balance BalancedCharges BalancedBoard BalancedRoot BalancedPrepare.
Require Transport.
Set Implicit Arguments.

Definition direct (rules:Rel named) (uniform:bool) (D E:named) :=
 exists L R P Q C G H B B' eta,
   rules L R /\ extension L R P Q C G H B B' eta /\
   renaming D P /\ renaming E Q /\ (uniform=true -> uniform_pair L R B B').
Definition balanced_rules (rules:Rel named) :=
 forall L R,rules L R -> visible L /\ visible R /\ balanced L R.
Lemma toll_iso (D E:named) (N:renaming D E) a : toll D a=toll E a.
Proof.
 destruct N as [i [I _]]. unfold toll,heads.
 rewrite !Transport.sum_heads, <- (vsum_perm _ (proj1 I)),vsum_map.
 apply vsum_ext. intros x X. fold args. rewrite <- (proj2 (proj2 (proj2 I _ X))).
 rewrite filter_length_map. f_equal. apply filter_ext_in. intros y Y.
 rewrite (proj1 (proj2 I y (closed_args (well D) _ _ X Y)));auto.
Qed.
Lemma balanced_direct rules u D E (B:balanced_rules rules) (A:direct rules u D E) :
 face D E /\ forall a,toll D a=toll E a.
Proof.
 destruct A as (L&R&P&Q&C&G&H&W&V&eta&A&T&N&M&_).
 destruct (B L R A) as [X [Y J]].
 assert (Z:plug L R P Q) by (exists C,G,H,W,V,eta;auto).
 destruct (step_balance (balance_face X Y J) (proj2 (proj2 J)) Z) as [F [_ [_ U]]].
 split.
 - exact (face_chain (share_face (rename_index N))
       (face_chain F (share_face (named_sym (rename_index M))))).
 - intro a. rewrite (toll_iso N),(toll_iso M);auto.
Qed.
Lemma lift_direct rules u D E X Y K J J' W V mu
 (R0:variants rules) (A:direct rules u D E)
 (O:extension D E X Y K J J' W V mu) (H:uniform_pair D E W V) : direct rules u X Y.
Proof.
 destruct A as (L&R&P&Q&C&G&G'&B&B'&eta&T&A&[d I]&[e I']&N).
 destruct (@step87_indexed L R P Q D E C G G' K J J' B B' W V eta mu d e
      A I I' (drop_residual O) (or_introl H) X Y (out1 O) (out2 O)
      (conj (residual O) (inherited O)))
    as (f&X'&Y'&F&S&T'&U&U'&M&Z&P1&Q1&K0).
 exists (relnamed f L),(relnamed f R),X',Y',F,S,T',U,U',eta.
 split;[exact (R0 _ _ f T M)|]. split;[exact Z|split;auto].
Qed.

Lemma same_board (D X:named) K G W (C:graph_ok K) (A:board_ok D K G W) (O:graph_of X=output G W)
 (U:same_targets D W) :
 extension D D X X K G G W W (RootMaps.transport D D) /\ uniform_pair D D W W.
Proof.
 pose proof (proj1 (proj2 (named_refl D))) as F.
 split;[constructor|split;auto].
 - auto.
 - exact A.
 - exact A.
 - exact F.
 - exact (per_root F).
 - split.
   + intros x y a P Q R T. rewrite (held A U x y P Q ltac:(congruence)).
     destruct (W y) eqn:Y;[|exact Logic.I]. apply bisim_refl;[exact C|].
     exact (proj1 (proj2 (proj2 (proj2 (proj2 A)))) _ _ Q Y).
   + intros x X0. destruct (W x) as [y|] eqn:H;auto.
     pose proof (proj2 (proj2 (proj2 (proj2 (proj2 A)))) _ _ X0 H) as M.
     simpl;unfold RootMaps.transport;rewrite (lookup _ M);auto.
 - exact O.
 - exact O.
 - exact (proj1 (proj2 (named_refl X))).
 - intros x y M. assert (x=y) by (apply (distinct X (proj1 M) (proj1 (proj2 M)));apply M).
   subst y. pose proof (proj1 M) as T. rewrite O in T.
   destruct (@before_root D K G W (proj1 A) x T) as [T1|T1];[left;unfold mates|right];auto.
Qed.

Section Chain.
Context {D E F X Y Z:named} {K G H I:graph} {W V T:board}
 {eta mu:nat->nat}.
Variable A:extension D E X Y K G H W V eta.
Variable B:extension E F Y Z K H I V T mu.
Variable U:uniform_pair D E W V.
Variable R:uniform_pair E F V T.
Variable N:face D E.
Lemma through_input x y a (X0:live D x) (Y0:live F y)
 (L:label D x=inr a) (M:label F y=inr a) : W x=T y.
Proof.
 assert (D0:occurs D a) by (exists x;auto).
 destruct (proj1 (proj1 (proj2 N) a) D0) as [z [Z0 Q]].
 rewrite (proj2 (proj2  (Monotonicity.uniform_options A U)) x z X0 Z0 ltac:(congruence)).
 exact (proj2 (proj2  (Monotonicity.uniform_options B R)) z y Z0 Y0 ltac:(congruence)).
Qed.
Lemma through_extension :
 extension D F X Z K G I W T (RootMaps.transport D F) /\ uniform_pair D F W T.
Proof.
 pose proof (align_merge (Indexed.paired A) (Indexed.paired B)) as D0.
 split.
 - constructor.
   + exact (ctx_ok A).
   + exact (first_ok A).
   + exact (second_ok B).
   + exact D0.
   + exact (per_root D0).
   + split.
     * intros x y a X0 Y0 L M. rewrite (through_input _ _ X0 Y0 L M).
       destruct (T y) as [z|] eqn:J;[|exact Logic.I]. apply bisim_refl;[exact (ctx_ok A)|].
       exact (proj1 (proj2 (proj2 (proj2 (proj2 (second_ok B))))) _ _ Y0 J).
     * intros x X0. rewrite (proj2 (compat B) x X0),(proj2 (compat A) x X0).
       destruct (W x) as [u|] eqn:J;auto. simpl. f_equal.
       pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (first_ok A))))) _ _ X0 J) as H0.
       pose proof (eta_mate A H0) as M.
       exact (mate_unique (mate_cat M (eta_mate B (proj1 (proj2 M)))) (per_root D0 H0)).
   + exact (out1 A).
   + exact (out2 B).
   + exact (align_merge (residual A) (residual B)).
   + intros x z L. destruct (proj1 (residual A) _ (proj1 L)) as [y M].
     destruct (proj1 (residual B) _ (proj1 (proj2 M))) as [u Q].
     rewrite (mate_unique L (mate_cat M Q)).
     destruct (inherited A M) as [J|[J J1]],(inherited B Q) as [K0|[K0 K1]].
     * left;exact (mate_cat J K0).
     * exfalso;exact (separate (proj1 (second_ok A)) (proj1 (proj2 (second_ok A)))
           _ (proj1 (proj1 (proj2 J))) K0).
     * subst x. exfalso;exact (separate (proj1 (first_ok B)) (proj1 (proj2 (first_ok B)))
           _ (proj1 (proj1 K0)) J).
     * right;split;congruence.
 - split;[apply U|split;[apply R|]].
   intros x y u v X0 Y0 L H0 H1.
   destruct (typed (proj1 (proj1 (proj2 (proj2 (first_ok A))))) x H0)
     as [_ [[a Z0] _]]. change (label G x=inr a) in Z0.
   rewrite (proj2 (part_left (proj1 (first_ok A)) _ X0)) in Z0.
   pose proof (through_input _ _ X0 Y0 Z0 ltac:(congruence));congruence.
Qed.
End Chain.

(* A finite set of forbidden vertex identifiers suffices for a path,
   even when the set of rules is infinite. *)
Theorem lift_fresh_path rules (U:variants rules) (M:balanced_rules rules) u D E
 (A:path (direct rules u) D E) :
 exists l:list nat,forall K G W X,graph_ok K -> (forall x,In x l -> ~live K x) ->
   board_ok D K G W -> same_targets D W -> clean_board D K W -> graph_of X=output G W ->
   exists H V Y,extension D E X Y K G H W V (RootMaps.transport D E) /\
      uniform_pair D E W V /\ path (direct rules u) X Y.
Proof.
 induction A as [D|D F E Step Tail IH].
 - exists nil;intros K G W X C _ P J N O.
   destruct (@same_board D X K G W C P O J). exists G,W,X;split;auto;split;auto;constructor.
 - destruct IH as [l IH]. exists (verts F++l)%list;intros K G W X C Z P J N O.
   pose proof (balanced_direct M Step) as [B T].
   assert (Q:forall x,live F x -> ~live K x) by (intros;apply Z,in_or_app;auto).
   destruct (@balanced_outer D F X K G W B T C P J O N Q) as (Y&H&V&A&R&S).
   assert (Q':forall x,In x l -> ~live K x) by (intros;apply Z,in_or_app;auto).
   destruct (IH K H V Y C Q' (second_ok A) (proj1 (proj2 R)) S (out2 A))
     as (I&V'&Y'&A'&R'&S').
   destruct (through_extension A A' R R' B) as [B0 B1].
   exists I,V',Y'. split;auto. split;auto.
   eapply go;[exact (lift_direct U Step A R)|exact S'].
Qed.

Theorem balanced_lift rules (U:variants rules) (M:balanced_rules rules) u D E
 (A:path (direct rules u) D E) K G W X
 (C:graph_ok K) (P:board_ok D K G W) (J:same_targets D W)
 (O:graph_of X=output G W) :
 exists X' Y K' G' H W' V,
    prepared D K K' W W' /\ renaming X X' /\
    extension D E X' Y K' G' H W' V (RootMaps.transport D E) /\
    uniform_pair D E W' V /\ path (direct rules u) X' Y.
Proof.
 destruct (lift_fresh_path U M A) as [l L].
 destruct (@prepare_board D X K G W l C P J O)
    as (X'&K'&G'&W'&F&C'&P'&J'&N&Z&O'&R).
 destruct (L K' G' W' X' C' Z P' J' N O') as (H&V&Y&A0&A1&A2).
 exists X',Y,K',G',H,W',V. auto.
Qed.
