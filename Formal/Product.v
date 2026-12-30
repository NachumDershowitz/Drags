(* Lemma 63. Products are relational, to allow arbitrary enumerations
   of the same vertex set. The board is the union of the two components.
   A crossing board supplies a switchboard by assigning each wire to one
   of its possible directions. Shared vertices are allowed throughout. *)
From Coq Require Import List Arith Lia Bool.
Require Import Wiring Atoms Sharing Sums.
Import ListNotations.
Set Implicit Arguments.

Definition product ar D E (W:board) R :=
 Good ar R /\ exists S, Good ar S /\ union D E S /\
 crossing D E W /\ valid S W /\ same_data (output S W) R.
Definition avoids (W:board) E := forall x, live E x -> W x=None.
Definition joint ar C D E :=
 exists G, Good ar G /\ part C G /\ part D G /\ part E G.
Definition core_data D S := forall x,live D x->live S x /\ label D x=label S x /\ args D x=args S x.

Lemma part_core D S : part D S -> core_data D S.
Proof. intros P x X. specialize (P x X). tauto. Qed.
Lemma part_degree D S x : part D S -> live D x -> deg D x=deg S x.
Proof. intros P X. exact (proj2 (proj2 (proj2 (P x X)))). Qed.
Lemma part_in D S x : part D S -> live D x -> live S x.
Proof. intros P X. exact (proj1 (P x X)). Qed.
Lemma core_pred D S : graph_ok D -> core_data D S -> forall r,pred D r<=pred S r.
Proof. intros U P r. apply pred_mono; auto. intros x X. specialize (P x X). tauto. Qed.
Lemma swap_union D E S : union D E S -> union E D S.
Proof. intros [P [Q K]]. split;[auto|split;auto]. intro x; rewrite K;tauto. Qed.
Lemma part_union D E S G : part D G -> part E G -> union D E S -> part S G.
Proof.
 intros A B [C [D' F]] x X. apply F in X. destruct X as [Y|Y].
 - destruct (A x Y) as [I [J [K L]]],(C x Y) as [_ [M [N P]]].
   repeat split;auto;congruence.
 - destruct (B x Y) as [I [J [K L]]],(D' x Y) as [_ [M [N P]]].
   repeat split;auto;congruence.
Qed.
Lemma union_unique D E S T (s:graph_ok S) (t:graph_ok T) :
 union D E S -> union D E T -> same_data S T.
Proof.
 intros A B. eapply on_common;[exact s|exact t| |apply self_part|].
 - eapply part_union;[apply (proj1 B)|apply (proj1 (proj2 B))|apply A].
 - intro x. rewrite (proj2 (proj2 A)),(proj2 (proj2 B));tauto.
Qed.
Lemma data_sym D E : same_data D E -> same_data E D.
Proof.
 intros [V H]. split;[intro x;rewrite V;tauto|]. intros x X.
 destruct (H x (proj2 (V _) X)). intuition congruence.
Qed.
Lemma data_trans D E F : same_data D E -> same_data E F -> same_data D F.
Proof.
 intros [V H] [U K]. split;[intro x; rewrite V,U;tauto|]. intros x X.
 destruct (H x X) as [A [B C]],(K x (proj1 (V _) X)) as [A' [B' C']].
 repeat split;congruence.
Qed.
Lemma data_refl D : same_data D D.
Proof. split;intros;auto;tauto. Qed.
Lemma data_same D E : same D E -> same_data D E.
Proof.
 intros [N L X R]. split; [unfold live,verts;rewrite N;tauto|].
 intros x Y. repeat split;auto.
Qed.
Lemma data_part D E (d:graph_ok D) (e:graph_ok E) :
 same_data D E -> part D E.
Proof.
 intro H. destruct H as [V K].
 assert (A:core_data D E) by
   (intros x X; specialize (K x X); specialize (V x);tauto).
 assert (B:core_data E D).
 { intros x X. specialize (V x). destruct (K x (proj2 V X)) as [L [U _]].
   split; [tauto|]. split;auto. }
 intros x X. destruct (K x X) as [L [U R]]. split;[apply V;auto|].
 split;auto. split;auto. unfold deg. rewrite R.
 pose proof (core_pred d A x). pose proof (core_pred e B x). lia.
Qed.
Lemma wire_deg ar D W x : Good ar D -> valid D W -> W x=None ->
 deg (output D W) x = deg D x.
Proof.
 intros G V N. unfold deg,output,roots. rewrite Nat.add_comm, (indegree_preserved x G V N). lia.
Qed.
Lemma wire_live D W x : live (output D W) x <-> live D x /\ W x=None.
Proof. apply alive. Qed.
Lemma wire_core P S W (C:core_data P S) (A:chain_ok P W) (B:chain_ok S W) :
 core_data (output P W) (output S W).
Proof.
 intros x X. apply wire_live in X. destruct X as [X N].
 destruct (C x X) as [Y [L E]]. split; [apply wire_live;auto|]. split;auto.
 change (map (rho P W) (args P x)=map (rho S W) (args S x)).
 rewrite E. apply map_ext. intro y. apply terminal_unique;auto using resolves, terminal.
Qed.
Lemma wire_part ar P S W (p:Good ar P) (s:Good ar S)
 (C:part P S) (A:valid P W) (B:valid S W) : part (output P W) (output S W).
Proof.
 intros x X. destruct (wire_core (part_core C) (proj1 A) (proj1 B) x X) as [Y [L E]].
 split;auto. split;auto. split;auto. apply wire_live in X. destruct X as [X N].
 rewrite (wire_deg x p A N),(wire_deg x s B N). exact (part_degree x C X).
Qed.
Lemma fixed_operand P S W (p:graph_ok P) (C:part P S) (A:avoids W P) :
 core_data P (output S W).
Proof.
 intros x X. destruct (C x X) as [Y [L [K _]]]. split.
 - apply wire_live;auto.
 - split;auto. change (args P x=map (rho S W) (args S x)). rewrite <- K.
   rewrite <- (map_id (args P x)) at 1. apply map_ext_in. intros y Y'.
   symmetry;apply unchanged,A. eapply closed_args;eauto.
Qed.
Lemma fixed_part_after ar P S W (p:graph_ok P) (s:Good ar S) (C:part P S)
 (A:avoids W P) (B:valid S W) : part P (output S W).
Proof.
 intros x X. destruct (fixed_operand p C A x X) as [Y [L E]].
 split;auto. split;auto. split;auto. rewrite (wire_deg x s B (A x X)). exact (part_degree x C X).
Qed.

(* Restriction decreases predecessors and load, and increases the
   available capacity. In the opposite direction an origin avoided by
   the new operand gets no additional predecessors. *)
Lemma supported_le L S (f g:nat->nat) :
 NoDup L ->
 (forall x, In x L -> In x S -> f x<=g x) ->
 (forall x, In x L -> ~In x S -> f x=0) ->
 vsum L f <= vsum S g.
Proof.
 intros D M Z. set (h:=fun x=>if in_dec Nat.eq_dec x S then true else false).
 assert (I:incl (filter h L) S).
 { intros x X. apply filter_In in X. unfold h in X. destruct in_dec;intuition discriminate. }
 eapply Nat.le_trans;[|exact (vsum_sub g (NoDup_filter h D) I)].
 clear D I. induction L as [|x l H]; simpl;[lia|].
 assert (B:vsum l f <= vsum (filter h l) g).
 { apply H. intros y Y Z0. apply M;[now right|exact Z0]. intros y Y Z0. apply Z;[now right|exact Z0]. }
 unfold h at 1. destruct (in_dec Nat.eq_dec x S) as [X|X];simpl.
 - specialize (M x (or_introl eq_refl) X). lia.
 - rewrite (Z x (or_introl eq_refl) X). exact B.
Qed.
Lemma outside_pred P E S r (s:graph_ok S) (e:graph_ok E) (J:union P E S)
 (N:~live E r) : pred S r<=pred P r.
Proof.
 destruct J as [U [V K]]. rewrite !pred_sum. apply supported_le; [apply s| |].
 - intros x X Y. rewrite (proj1 (proj2 (proj2 (U x Y)))); auto.
 - intros x X Y. apply count_occ_not_In. intro Z. apply N.
   assert (L:live E x) by (apply K in X;tauto).
   eapply closed_args; [exact e|exact L|]. rewrite (proj1 (proj2 (proj2 (V x L)))); auto.
Qed.
Lemma load_le ar D E W r (d:Good ar D) (e:Good ar E) (U:chain_ok D W) (V:chain_ok E W)
 (M:forall x, live D x -> dead W x -> live E x /\ pred D x<=pred E x) :
 load D W r <= load E W r.
Proof.
 rewrite (charge_sum W r d),(charge_sum W r e). apply supported_le;[apply d| |].
 - intros x X Y. destruct (anc D W r x) eqn:A; [|lia].
   apply (anc_iff r x U) in A. rewrite (proj2 (anc_iff r x V) A).
   destruct (split_reach A) as [v [H _]]. apply (proj2 (M x X (ex_intro _ v H))).
 - intros x X Y. destruct (anc D W r x) eqn:A; [|auto].
   apply (anc_iff r x U) in A. destruct (split_reach A) as [v [H _]].
   exfalso. apply Y. apply (M x X (ex_intro _ v H)).
Qed.
Lemma promote P S W (U:part P S) (V:chain_ok P W) : chain_ok S W.
Proof.
 split;[|apply V]. intros x y H. destruct (typed V x H) as [X [[a A] Y]].
 destruct (U x X) as [X' [L _]]. split;[auto|]. split.
 - exists a. change (label S x=inr a). rewrite <- L;auto.
 - exact (proj1 (U y Y)).
Qed.
Lemma restrict_valid ar P S W (p:Good ar P) (s:Good ar S) (U:part P S)
 (V:valid S W) (legal_P:legal P W) : valid P W.
Proof.
 assert (A:chain_ok P W) by (split; [auto|apply (proj1 V)]).
 split;[auto|]. intro r. destruct (in_dec Nat.eq_dec r (verts P)) as [R|N].
 - pose proof (core_pred (wf_from_signature p) (part_core U)) as K.
   assert (T:load P W r<=load S W r).
   { eapply load_le;[exact p|exact s|exact A|apply V|].
     intros x X _;split;[apply (U _ X)|apply K]. }
   pose proof (part_degree r U R) as D. unfold deg,roots in D.
   specialize (K r). pose proof (proj2 V r). lia.
 - rewrite (load_zero r legal_P N);lia.
Qed.
Lemma data_valid ar D E W (d:Good ar D) (e:Good ar E) (H:same_data D E)
 (V:valid D W) : valid E W.
Proof.
 pose proof (wf_from_signature d) as d'. pose proof (wf_from_signature e) as e'.
 exact (restrict_valid e d (data_part e' d' (data_sym H)) V
     (typed (promote (data_part d' e' H) (proj1 V)))).
Qed.
Lemma output_good ar D W (d:Good ar D) (V:valid D W) : Good ar (output D W).
Proof. apply well_formed; [auto|apply V]. Qed.
Lemma data_output ar D E W (d:Good ar D) (e:Good ar E) (H:same_data D E)
 (V:valid D W) (U:valid E W) : same_data (output D W) (output E W).
Proof.
 eapply on_common; [eapply wf_from_signature;exact (output_good d V)|
 eapply wf_from_signature;exact (output_good e U)| |apply self_part|].
 - apply (wire_part d e);auto. apply data_part;auto; eapply wf_from_signature; eauto.
 - intro x. rewrite !wire_live,(proj1 H). tauto.
Qed.

Lemma framed_live P E S W x (J:union P E S) (N:avoids W E) :
 live (output S W) x <-> live (output P W) x \/ live E x.
Proof.
 rewrite !wire_live,(proj2 (proj2 J)). specialize (N x);tauto.
Qed.
Lemma wired_union ar P E S W (p:Good ar P) (e:Good ar E) (s:Good ar S)
 (J:union P E S) (N:avoids W E) (A:valid P W) (B:valid S W) :
 union (output P W) E (output S W).
Proof.
 split;[exact (wire_part p s (proj1 J) A B)|]. split.
 - exact (fixed_part_after (wf_from_signature e) s (proj1 (proj2 J)) N B).
 - intro x. exact (framed_live x J N).
Qed.

(* Recover the full capacity inequalities from the sum after wiring.
   At a deleted origin all incoming edges already belonged to P. At a
   survivor the comparison is against the indegree in the observed sum. *)
Theorem wire_extend ar P E S T W
 (p:Good ar P) (e:Good ar E) (s:Good ar S) (t:Good ar T)
 (J:union P E S) (N:avoids W E) (A:valid P W) (R:union (output P W) E T) :
 valid S W /\ same_data (output S W) T.
Proof.
 pose proof (wf_from_signature s) as sg. pose proof (wf_from_signature e) as eg.
 pose proof (promote (proj1 J) (proj1 A)) as B.
 assert (K:core_data (output S W) T).
 { intros x X. pose proof (proj1 (framed_live x J N) X) as M.
   destruct M as [Y|Y].
   - destruct (wire_core (part_core (proj1 J)) (proj1 A) B x Y) as [_ [L D]].
     destruct (proj1 R x Y) as [V [L' [D' _]]]. repeat split;auto;congruence.
   - destruct (fixed_operand eg (proj1 (proj2 J)) N x Y) as [_ [L D]].
     destruct (proj1 (proj2 R) x Y) as [V [L' [D' _]]]. repeat split;auto;congruence. }
 assert (V:valid S W).
 { split;[auto|]. intro x. destruct (in_dec Nat.eq_dec x (verts S)) as [X|X].
   2: { rewrite (load_zero x (typed B) X);lia. }
   destruct (W x) as [y|] eqn:Y.
   - assert (O:~live E x) by (intro H;specialize (N x H);congruence).
     assert (U:live P x) by (apply (proj2 (proj2 J)) in X;tauto).
     assert (M:load S W x <= load P W x).
     { apply (load_le x s p B (proj1 A)). intros z Z [u E'].
       assert (F:~live E z) by (intro H;specialize (N z H);congruence).
       split;[apply (proj2 (proj2 J)) in Z;tauto|exact (outside_pred z sg eg J F)]. }
     pose proof (outside_pred x sg eg J O).
     pose proof (part_degree x (proj1 J) U) as D. unfold deg,roots in D.
     pose proof (proj2 A x). lia.
   - assert (D:deg S x=deg T x).
     { destruct (proj1 (proj2 (proj2 J) x) X) as [U|U].
       - rewrite <- (part_degree x (proj1 J) U), <- (wire_deg x p A Y).
         apply (part_degree x (proj1 R)). apply wire_live;auto.
       - rewrite <- (part_degree x (proj1 (proj2 J)) U). apply (part_degree x (proj1 (proj2 R)) U). }
     pose proof (core_pred (wf_from_signature (well_formed s B)) K x) as M.
     rewrite (predecessor_formula x s B Y) in M. unfold deg,roots in D; lia. }
 split;[exact V|].
 eapply union_unique; [exact (wf_from_signature (output_good s V))|exact (wf_from_signature t)|
    exact (wired_union p e s J N A V)|exact R].
Qed.

(* Wires that must be evaluated inside the new parentheses. *)
Definition between P E x y :=
 (live P x /\ live E y) \/ (live E x /\ live P y).
Definition outside_C C (W:board) : board :=
 fun x => match W x with
 | Some y => if has C x || has C y then None else Some y
 | None=>None end.
Lemma outside_spec C W x y : outside_C C W x = Some y <->
 W x=Some y /\ ~live C x /\ ~live C y.
Proof.
 unfold outside_C. destruct (W x) as [u|] eqn:F; [|intuition discriminate].
 destruct (has C x) eqn:X,(has C u) eqn:U; simpl;
 assert (H:has C x=true <-> live C x) by apply has_iff;
 assert (I:has C u=true <-> live C u) by apply has_iff;
 rewrite X in H; rewrite U in I; split.
 all: try discriminate.
 all: try (intros [A [B D]]; inversion A; subst; intuition congruence).
 intro T; inversion T; subst; intuition congruence.
Qed.
Lemma outside_avoids C W : avoids (outside_C C W) C.
Proof.
 intros x X. destruct (outside_C C W x) as [y|] eqn:E;auto.
 apply outside_spec in E;tauto.
Qed.
Lemma outside_sub C W : sub (outside_C C W) W.
Proof. intros x y H. apply outside_spec in H;tauto. Qed.
Lemma flatten_cross C D E P A Z (J:union C D P)
 (X:crossing C D A) (Y:crossing (output P A) E Z) x y (K:join A Z x=Some y) :
 between C D x y \/ between C E x y \/ between D E x y.
Proof.
 destruct (join_inversion A Z x K) as [U|[_ V]]; [left;apply X;auto|].
 specialize (Y x y V). change (between (output P A) E x y) in Y.
 unfold between in *. rewrite !wire_live,!(proj2 (proj2 J)) in Y. tauto.
Qed.
Lemma outer_edge C D E P A Z (J:union C D P)
 (X:crossing C D A) (Y:crossing (output P A) E Z) :
 crossing D E (outside_C C (join A Z)).
Proof.
 intros x y H. apply outside_spec in H. destruct H as [K [I L]].
 pose proof (flatten_cross J X Y x K) as T.
 change (between D E x y). unfold between in T|-*. tauto.
Qed.
Lemma transport_cross C D E P A Z K F (J:union C D P) (L:union D E K)
 (X:crossing C D A) (Y:crossing (output P A) E Z)
 (V:chain_ok K (outside_C C (join A Z))) (U:chain_ok F (outside_C C (join A Z))) :
 crossing C (output K (outside_C C (join A Z)))
   (transport F (outside_C C (join A Z)) (join A Z)).
Proof.
 set (W:=join A Z). set (B:=outside_C C W).
 intros x y T. unfold transport in T.
 destruct (B x) eqn:N; [discriminate|].
 destruct (W x) as [v|] eqn:E';[|discriminate]. inversion T;subst y.
 assert (M:live C x \/ live C v).
 { destruct (has C x) eqn:H, (has C v) eqn:I.
   - left. now apply has_iff.
   - left. now apply has_iff.
   - right. now apply has_iff.
   - unfold B,outside_C in N. rewrite E',H,I in N; discriminate. }
 assert (R:between C K x v).
 { pose proof (flatten_cross J X Y x E') as J'. unfold between in J'|-*.
   rewrite !(proj2 (proj2 L)). tauto. }
 destruct R as [[Cx Kv]|[Kx Cv]].
 - left. split;[exact Cx|]. change (live (output K B) (rho F B v)).
   assert (R:rho F B v=rho K B v) by (apply terminal_unique;auto using resolves,terminal).
   rewrite R. exact (rho_in v V Kv).
 - right. split.
   + apply wire_live;auto.
   + change (live C (rho F B v)). rewrite (unchanged F B v (outside_avoids C W v Cv));auto.
Qed.
Lemma restrict_cross G D E K W (U:union D E K) (T:part K G)
 (V:valid G W) (X:crossing D E W) : legal K W.
Proof.
 intros x y H. specialize (X _ _ H). change (between D E x y) in X.
 unfold between in X. assert (L:live K x) by (apply (proj2 (proj2 U));tauto).
 assert (R:live K y) by (apply (proj2 (proj2 U));tauto).
 destruct (typed (proj1 V) x H) as [_ [[a A] _]]. split;auto. split;auto.
 exists a. change (label K x=inr a). rewrite (proj1 (proj2 (T _ L))). exact A.
Qed.
Lemma union_left_replace ar D E F U
 (d:Good ar D) (u:Good ar U) (S:same_data D U)
 (H:union U E F) : union D E F.
Proof.
 split.
 - exact (part_chain (data_part (wf_from_signature d) (wf_from_signature u) S) (proj1 H)).
 - split; [apply H|]. intro x. rewrite (proj2 (proj2 H)), (proj1 S);tauto.
Qed.
Theorem product_exchange ar C D W G : product ar C D W G -> product ar D C W G.
Proof.
 intros [g [S [s [U [X [V K]]]]]]. split;auto. exists S. split;auto.
 split; [apply swap_union;auto|]. split;[|auto].
 intros x y T. specialize (X _ _ T). tauto.
Qed.

Theorem regroup ar C D E A Z H T :
 Good ar C -> Good ar D -> Good ar E -> joint ar C D E ->
 product ar C D A H -> product ar H E Z T -> avoids A E ->
 exists B Y U, product ar D E B U /\ product ar C U Y T.
Proof.
 intros c d e [G [g [Cg [Dg Eg]]]] [h [P [p [J [X [V Ph]]]]]]
   [t [Q [q [L [Y [Zq Qt]]]]]] N.
 assert (Pg:part P G) by (exact (part_union Cg Dg J)).
 destruct (sums_exist g (wf_from_signature p) (wf_from_signature e) Pg Eg)
  as (F & f & _ & FJ).
 pose proof (output_good p V) as pa.
 pose proof (union_left_replace pa h Ph L) as QJ.
 destruct (wire_extend p e f q FJ N V QJ) as [Aok Eq].
 pose proof (output_good f Aok) as fa.
 pose proof (data_valid q fa (data_sym Eq) Zq) as Zok.
 assert (Zx:crossing (output P A) E Z).
 { intros x y R. specialize (Y x y R).
   change (between H E x y) in Y. change (between (output P A) E x y).
   unfold between. rewrite !(proj1 Ph);exact Y. }
 set (W:=join A Z).
 destruct (converse_staging f Aok Zok) as [Wok [WF _]].
 assert (WT:same_data (output F W) T).
 { eapply data_trans; [apply data_sym, data_same; exact WF|].
   eapply data_trans; [exact (data_output fa q Eq Zok Zq)|auto]. }
 pose proof (part_chain (proj1 (proj2 J)) (proj1 FJ)) as Df.
 pose proof (proj1 (proj2 FJ)) as Ef.
 destruct (sums_exist f (wf_from_signature d) (wf_from_signature e) Df Ef)
   as (K & k & Kf & KJ).
 assert (KF:union K C F).
 { split;[auto|]. split;[exact (part_chain (proj1 J) (proj1 FJ))|].
   intro x. rewrite (proj2 (proj2 FJ)), (proj2 (proj2 J)), (proj2 (proj2 KJ));tauto. }
 set (B:=outside_C C W). set (R:=transport F B W).
 assert (BC:crossing D E B) by (exact (outer_edge J X Zx)).
 assert (Bok:valid F B) by (exact (valid_subset Wok (outside_sub C W))).
 pose proof (restrict_valid k f Kf Bok (restrict_cross KJ Kf Bok BC)) as Bk.
 pose proof (output_good k Bk) as kb.
 exists B,R,(output K B). split.
 - split; [exact kb|]. exists K. split;auto. split;auto. split;auto. split;[auto|apply data_refl].
 - split; [exact t|]. exists (output F B). split; [exact (output_good f Bok)|].
   split; [apply swap_union;exact (wired_union k c f KF (outside_avoids C W) Bk Bok)|].
   split; [exact (transport_cross J KJ X Zx (proj1 Bk) (proj1 Bok))|].
   destruct (staging f Wok (outside_sub C W)) as [_ [U [I _]]].
   split; [exact U|]. exact (data_trans (data_same I) WT).
Qed.
Theorem regroup_back ar C D E A Z H T :
 Good ar C -> Good ar D -> Good ar E -> joint ar C D E ->
 product ar D E A H -> product ar C H Z T -> avoids A C ->
 exists B Y U, product ar C D B U /\ product ar U E Y T.
Proof.
 intros c d e [G [g [Cg [Dg Eg]]]] X Y N.
 assert (J:joint ar E D C) by (exists G;auto).
 destruct (regroup e d c J (product_exchange X) (product_exchange Y) N) as [B [W [U [P Q]]]].
 exists B,W,U; split; apply product_exchange;auto.
Qed.

Definition idle_board : board := fun _ => None.
Lemma valid_idle D W (N:forall x, W x=None) : valid D W.
Proof.
 split;[split|].
 - intros x y H;rewrite N in H;discriminate.
 - intros x R. destruct (split_reach R) as [v [E _]]. rewrite N in E;discriminate.
 - intro x. unfold load. induction (heads D) as [|y l I];simpl;auto.
   + lia.
   + unfold anc at 1. unfold limit at 1. simpl. rewrite N;auto.
Qed.
Theorem product_empty ar D : Good ar D -> product ar D empty idle_board D.
Proof.
 intro G. split;auto. exists D;split;auto. split;[apply (lemma62_laws D D D)|].
 split;[intros x y E;discriminate|]. split.
 - apply valid_idle;auto.
 - apply data_sym,data_same,idle;auto.
Qed.
Theorem empty_forces_identity ar D W R : Good ar D -> product ar D empty W R ->
 (forall x, W x=None) /\ same_data R D.
Proof.
 intros d [r [S [s [J [X [V K]]]]]].
 assert (N:forall x,W x=None).
 { intro x. destruct (W x) as [y|] eqn:E;auto. specialize (X _ _ E).
   destruct X as [[_ F]|[F _]];contradiction. }
 split;auto. apply data_sym. eapply data_trans;[|exact K].
 eapply data_trans; [|apply data_same,idle;exact N].
 eapply union_unique; [exact (wf_from_signature d)|exact (wf_from_signature s)|
       |exact J]. apply (lemma62_laws D D D).
Qed.

Definition tip (s z n:nat) := Graph [s] (fun _=>inr z) (fun _=>[]) (fun _=>n).
Definition extend D (s z n:nat) :=
 Graph (verts D ++ [s])
   (fun x=>if Nat.eq_dec x s then inr z else label D x)
   (fun x=>if Nat.eq_dec x s then [] else args D x)
   (fun x=>if Nat.eq_dec x s then n else roots D x).
Definition single (s v:nat) := one (fun _=>Some v) s.
Lemma tip_good ar s z n : Good ar (tip s z n).
Proof.
 constructor; [repeat constructor;auto|intros;reflexivity|intros;contradiction].
Qed.
Section Isolated.
Variables (ar:nat->nat) (D:graph) (s z n v:nat).
Hypotheses (g:Good ar D) (N:~live D s) (V:live D v).
Let J:=extend D s z n.
Let W:=single s v.
Lemma ext_in x : live J x <-> live D x \/ x=s.
Proof. change (In x (verts D ++ [s]) <-> live D x \/ x=s). rewrite in_app_iff. simpl.
 unfold live;intuition congruence.
Qed.
Lemma ext_old x : live D x ->
 label J x=label D x /\ args J x=args D x /\ roots J x=roots D x.
Proof.
 intros X. unfold J,extend,label,args,roots; simpl. destruct Nat.eq_dec;intuition congruence.
Qed.
Lemma ext_tip :
 label J s=inr z /\ args J s=[] /\ roots J s=n.
Proof. unfold J,extend,label,args,roots;simpl. destruct Nat.eq_dec;intuition congruence. Qed.
Lemma ext_heads : heads J=heads D.
Proof.
 change (flat_map (args J) (verts D++[s])=flat_map (args D) (verts D)).
 rewrite flat_map_app. change (flat_map (args J) (verts D) ++ (args J s ++ []) =
                        flat_map (args D) (verts D)).
 rewrite (proj1 (proj2 ext_tip)),!app_nil_r.
 assert (F:forall l, incl l (verts D) -> flat_map (args J) l=flat_map (args D) l).
 { induction l as [|x l I];intro K;cbn [flat_map];auto.
   rewrite (proj1 (proj2 (ext_old x (K _ (or_introl eq_refl))))),I;auto.
   intros y Y;apply K;now right. }
 apply F;apply incl_refl.
Qed.
Lemma ext_zero : pred J s=0.
Proof.
 unfold pred. rewrite ext_heads. apply count_occ_not_In. intros H. apply in_flat_map in H.
 destruct H as [x [X S]]. apply N. eapply closed; eauto.
Qed.
Lemma ext_good : Good ar J.
Proof.
 constructor.
 - apply NoDup_app.
   + apply g.
   + repeat constructor;auto.
   + intros x X [E|[]]. subst;contradiction.
 - intros x X. change (length (args J x)=degree ar (label J x)).
   apply ext_in in X. destruct X as [X| ->].
   + destruct (ext_old x X) as [L [A _]]. rewrite A,L. apply g;auto.
   + rewrite (proj1 ext_tip),(proj1 (proj2 ext_tip));reflexivity.
 - intros x y X Y. apply ext_in. apply ext_in in X. change (In y (args J x)) in Y.
   destruct X as [X| ->].
   + rewrite (proj1 (proj2 (ext_old _ X))) in Y. left; eapply closed;eauto.
   + rewrite (proj1 (proj2 ext_tip)) in Y;contradiction.
Qed.
Lemma ext_union : union D (tip s z n) J.
Proof.
 split.
 - intros x X. split;[apply ext_in;auto|]. destruct (ext_old x X) as [L [A R]].
   split;auto. split;auto. unfold deg,pred. rewrite ext_heads, R. auto.
 - split.
   + intros x [<-|[]]. split;[apply ext_in;auto|]. destruct ext_tip as [L [A R]].
     split;auto. split;auto. unfold deg. rewrite ext_zero,R. reflexivity.
   + intro x; rewrite ext_in. change (live D x \/ x=s <-> live D x \/ In x [s]).
     simpl;intuition congruence.
Qed.
Lemma ext_cross : crossing D (tip s z n) W.
Proof.
 intros x y E. destruct (one_inversion (fun _=>Some v) s x E) as [-> H].
 inversion H; subst. right;split; [left;auto|auto].
Qed.
Lemma ext_valid : valid J W.
Proof.
 apply (proj2 (@singleton_capacity J (fun _=>Some v) s v
       ltac:(intros x y E;destruct (one_inversion (fun _=>Some v) s x E) as [-> H];
          inversion H;subst;split;[apply ext_in;auto|];split;
          [exists z; apply ext_tip|apply ext_in;auto]) ltac:(congruence) eq_refl)).
 rewrite ext_zero;lia.
Qed.
Theorem isolated_identity : product ar D (tip s z n) W D.
Proof.
 split;auto. exists J. split; [apply ext_good|]. split; [apply ext_union|].
 split;[apply ext_cross|]. split; [apply ext_valid|].
 eapply on_common; [exact (wf_from_signature (output_good ext_good ext_valid))|
      exact (wf_from_signature g)|apply self_part| |].
 - eapply fixed_part_after;[exact (wf_from_signature g)|exact ext_good|apply ext_union| |apply ext_valid].
   intros x X. apply one_other. congruence.
 - intro x. rewrite wire_live,ext_in. split.
   + intros [[X| ->] M];auto. unfold W,single in M.
     rewrite (one_wire (fun _=>Some v) s eq_refl) in M;discriminate.
   + intro X;split; [auto|]. apply one_other;congruence.
Qed.
End Isolated.

(* Individual switchboard components. A wire admitting either direction
   is assigned to the first direction, without altering its effect. *)
Definition goes D E (W:board) :=
 forall x y, W x=Some y -> live D x /\ live E y.
Definition switchboard D E W :=
 exists U V, goes D E U /\ goes E D V /\
 forall x y, W x=Some y <-> U x=Some y \/ V x=Some y.
Lemma crossing_switchboard D E (W:board) :
 crossing D E W <-> switchboard D E W.
Proof.
 split.
 - intro T.
   exists (fun x=>match W x with Some y=>if has D x && has E y then Some y else None | None=>None end),
          (fun x=>match W x with Some y=>if has D x && has E y then None else Some y | None=>None end).
   split.
   + intros x y. destruct (W x) as [v|] eqn:M; [|discriminate].
     destruct (has D x && has E v) eqn:A; [|discriminate].
     rewrite andb_true_iff,!has_iff in A. intro H;inversion H;subst;auto.
   + split.
     * intros x y. destruct (W x) as [v|] eqn:M; [|discriminate].
       destruct (has D x && has E v) eqn:A; [discriminate|].
       intro H;inversion H;subst. specialize (T x y M).
       assert (N:~ (live D x /\ live E y)).
       { rewrite <- !has_iff,<-andb_true_iff. congruence. }
       change ((live D x /\ live E y) \/ (live E x /\ live D y)) in T. tauto.
     * intros x y; destruct (W x); [destruct (_ && _)|]; intuition congruence.
 - intros [U [V [A [B H]]]] x y E'. apply H in E'.
   destruct E';[left;apply A|right;apply B];auto.
Qed.
Theorem product_unique ar D E W S T : product ar D E W S -> product ar D E W T ->
 same_data S T.
Proof.
 intros [_ [U [u [C [_ [V J]]]]]] [_ [K [k [L [_ [M N]]]]]].
 pose proof (union_unique (wf_from_signature u) (wf_from_signature k) C L) as F.
 exact (data_trans (data_sym J) (data_trans (data_output u k F V M) N)).
Qed.
Theorem isolated_all ar D s z n v R :
 Good ar D -> ~live D s -> live D v -> product ar D (tip s z n) (single s v) R -> same_data R D.
Proof.
 intros d N V H. eapply product_unique; [exact H|apply isolated_identity;auto].
Qed.

(* Connection to the explicit finite partition construction in Atoms. *)
Lemma union_disjoint P E S (p:graph_ok P) (e:graph_ok E) (s:graph_ok S)
 (J:union_data P E S) (D:forall x,live P x -> ~live E x)
 (R:forall x, live P x -> roots P x=roots S x)
 (T:forall x, live E x -> roots E x=roots S x) : union P E S.
Proof.
 destruct J as [U L B].
 assert (C:core_data P S).
 { intros x X. destruct (L x X);split;[apply U;auto|split;auto]. }
 assert (K:core_data E S).
 { intros x X. destruct (B x X); split;[apply U;auto|split;auto]. }
 assert (H:forall A M,graph_ok A -> graph_ok M ->
    core_data A S -> core_data M S ->
    (forall x,live S x <-> live A x \/ live M x) ->
    (forall x,live A x -> ~live M x) ->
    (forall x,live A x -> roots A x=roots S x) -> part A S).
 { intros A M a m G F V N W x X. destruct (G x X) as [Y [Y1 Y2]].
   split;auto. split;auto. split;auto. unfold deg. rewrite (W x X).
   pose proof (core_pred a G x) as H1.
   assert (H2:pred S x <= pred A x).
   { rewrite !pred_sum. apply supported_le; [apply s| |].
     - intros y Z Z'. now rewrite (proj2 (proj2 (G y Z'))).
     - intros y Z Z'. apply count_occ_not_In. intro I. apply (N x X).
       assert (M':live M y) by (apply V in Z;tauto).
       eapply closed_args;[exact m|exact M'|]. now rewrite (proj2 (proj2 (F y M'))). }
   lia. }
 split;[exact (H P E p e C K U D R)|]. split;[|exact U].
 apply (H E P e p K C);auto.
 - intro x.
   split;[intro Y;apply U in Y;destruct Y;auto|intro Y;apply U;destruct Y;auto].
 - intros x X Y;exact (D x Y X).
Qed.
Lemma private_coherent G W (g:graph_ok G) (w:valid G W) (P:private G W) :
 coherent G W.
Proof.
 split.
 - intros x y X Y L. destruct (keep W x) eqn:U, (keep W y) eqn:V;auto.
   + assert (x=y) by (apply P;[apply Wiring.keep_iff;auto|auto|auto]). congruence.
   + assert (y=x) by (apply P;[apply Wiring.keep_iff;auto|auto|auto]). congruence.
 - intros x y X Y L U V. assert (y=x) by (apply P;[apply Wiring.keep_iff;auto|auto|auto]).
   subst y. apply bisim_refl;[apply output_ok;auto|apply rho_in;[apply w|auto]].
Qed.
Theorem atomic_product ar D (g:Good ar D) :
 exists A B W S, partitioned A /\ partitioned B /\ apart A B /\
 Good ar A /\ Good ar B /\ union A B S /\ coherent S W /\ product ar A B W D.
Proof.
 destruct (atomic_decomposition g) as
   (A & B & S & W & a & b & s & X & Y & [N [U [R T]]] & C & P & V & I).
 pose proof (union_disjoint (wf_from_signature a) (wf_from_signature b)
   (wf_from_signature s) U (proj1 N) R T) as J.
 exists A,B,W,S. split;auto. split;auto. split;auto. split;auto.
 split;auto. split;auto. split;[exact (private_coherent (wf_from_signature s) V P)|].
 split;auto. exists S. split;auto. split;auto. split;auto. split;auto.
 now apply data_same.
Qed.
