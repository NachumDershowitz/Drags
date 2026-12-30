(* Staging on the wider class of ordered graphs used for named steps.
   Only closure of successors and emptiness at sprouts are needed here. *)
From Coq Require Import List Arith Bool Lia Permutation.
Require Import Wiring Sharing Sums Product CoherentStages Indexed Interface.
Require Fresh Transport.
Set Implicit Arguments.
Theorem ordered_budget d a b w r : graph_ok d -> chain_ok d w ->
 contracts d a b w -> a r=None ->
 load d w r = load d a r + load (wired d a) b r.
Proof.
 intros G W AB N. pose proof (Wiring.first_ok W AB) as A.
 pose proof (residual_ok W AB) as B.
 unfold load. pose proof (head_formula G (typed A)) as HH; unfold output,resolve in HH. rewrite HH, filter_length_map.
 apply partition_count; intro x.
 - rewrite (anc_iff r x W),(anc_iff r x A),(anc_iff r (rho d a x) B).
   eapply partition_paths; eauto.
 - rewrite (anc_iff r x A),(anc_iff r (rho d a x) B). eapply (disjoint_paths W AB); eauto.
Qed.
Theorem ordered_join d a b :
 graph_ok d -> valid d a -> valid (wired d a) b -> valid d (join a b).
Proof.
 intros G [A K] [B L]. pose proof (join_ok A B) as W. split; auto.
 intro r. destruct (a r) as [v|] eqn:E.
 - eapply Nat.le_trans; [|apply K]. apply filter_mono. intro x.
   rewrite (anc_iff r x W),(anc_iff r x A). intro T.
   eapply to_deleted; [apply B|exact T|congruence].
 - rewrite (ordered_budget r G W (join_contracts (typed B)) E).
   specialize (K r); specialize (L r); simpl in L; lia.
Qed.
Theorem ordered_residual d a b w : graph_ok d -> valid d w ->
 contracts d a b w -> valid (wired d a) b.
Proof.
 intros G [W K] AB. pose proof (residual_ok W AB) as B. split; auto.
 intro r. destruct (a r) as [v|] eqn:E.
 - rewrite (load_zero r (typed B)); [lia|]. rewrite alive. intuition congruence.
 - specialize (K r). rewrite (ordered_budget r G W AB E) in K. simpl. lia.
Qed.
Theorem ordered_result d a b w :
 graph_ok d -> chain_ok d w -> contracts d a b w ->
 same_data (wired (wired d a) b) (wired d w).
Proof.
 intros G W AB. apply data_same. constructor.
 - apply filter_twice. intro x. rewrite !kept. apply (surviving_b AB).
 - reflexivity.
 - intros. simpl. rewrite map_map. apply map_ext. intro y. symmetry.
   eapply compose_resolution; eauto.
 - intros x X. rewrite !alive in X. destruct X as [[_ N] _].
   simpl. rewrite (ordered_budget x G W AB N). lia.
Qed.
Theorem ordered_restage G A B H (g:graph_ok G)
 (a:valid G A) (b:valid (output G A) B)
 (c:coherent G A) (d:coherent (output G A) B)
 (U:sub H (join A B)) :
 let W:=join A B in let R:=Wiring.transport G H W in
 valid G H /\ valid (output G H) R /\ coherent (output G H) R /\
 same_data (output (output G A) B) (output (output G H) R).
Proof.
 intros W R. pose proof (ordered_join g a b) as v.
 pose proof (join_contracts (typed (proj1 b))) as J.
 pose proof (ordered_result g (proj1 v) J) as M.
 pose proof (transport_contracts G U) as K.
 pose proof (ordered_result g (proj1 v) K) as N.
 split;[eapply valid_subset;eauto|]. split;[exact (ordered_residual g v K)|].
 split;[|exact (data_trans M (data_sym N))].
 split;[exact (residual_full K (join_full (proj1 c) (proj1 d)))|].
 intros x y X Y L H1 H2. apply wire_live in X,Y. destruct X as [X X1],Y as [Y Y1].
 apply (proj2 (bisim_same N N _ _)).
 unfold R,W in *. rewrite (residual_resolve (proj1 v) K x X1),(residual_resolve (proj1 v) K y Y1).
 apply (proj1 (bisim_same M M _ _)).
 unfold resolve. rewrite !(compose_resolution (proj1 v) J).
 apply (Lemma47_coherent d),(Lemma47_coherent c).
 rewrite (keep_surviving K x X1) in H1. apply Wiring.keep_iff in H1.
 destruct H1 as [t Z]. destruct (proj1 (proj2 (typed (proj1 v) x Z))) as [l T].
 apply (sprouts_match g g x y (a:=l));auto. change (label G x=label G y) in L. now rewrite <- L.
Qed.

(* Data in a disjoint sum, including the roots of each component. *)
Definition intact A G := forall x,live A x ->
 live G x /\ label A x=label G x /\ args A x=args G x /\ roots A x=roots G x.
Lemma intact_core A G (S:intact A G) : component A G.
Proof. intros x X;specialize (S x X);tauto. Qed.
Lemma whole_left A C G (S:beside A C G) : intact A G.
Proof.
 intros x X. destruct (proj1 (proj2 S) _ X) as [L [R M]].
 rewrite map_id in M. split;[exact (proj1 (Indexed.part_left S x X))|auto].
Qed.
Lemma beside_flip A C G (S:beside A C G) : beside C A G.
Proof.
 destruct S as [P [L R]]. split;auto. rewrite map_id. rewrite map_id in P.
 eapply Permutation_trans;[apply Permutation_app_comm|auto].
Qed.
Lemma whole_right A C G (S:beside A C G) : intact C G.
Proof. exact (whole_left (beside_flip S)). Qed.
Lemma whole_chain A C G (R:intact A C) (T:intact C G) : intact A G.
Proof.
 intros x X. destruct (R x X) as [Y [J [M K]]], (T x Y) as [Z [L [P Q]]].
 repeat split;congruence.
Qed.
Lemma exact_sum A C G (a:graph_ok A) (c:graph_ok C) (g:graph_ok G)
 (R:intact A G) (S:intact C G) (D:forall x,live A x->~live C x)
 (U:forall x,live G x -> live A x \/ live C x) : beside A C G.
Proof.
 split.
 - rewrite map_id. apply NoDup_Permutation.
   + apply NoDup_app;auto;[exact (once a)|exact (once c)].
   + exact (once g).
   + intro x. rewrite in_app_iff. split;[intros [X|X];[apply (R x X)|apply (S x X)]|apply U].
 - split;intros x X;rewrite map_id;[specialize (R x X)|specialize (S x X)];tauto.
Qed.
Lemma combined_sum A C (a:graph_ok A) (c:graph_ok C) (D:forall x,live A x->~live C x) :
 graph_ok (Fresh.combine A C) /\ beside A C (Fresh.combine A C).
Proof.
 destruct (Fresh.combined a c D) as [U [g [_ [K J]]]].
 split;auto. apply exact_sum;auto.
 - intros x X. split;[apply (Wiring.either_side U);auto|].
   destruct (Wiring.part_left U x X). specialize (K x X).
   unfold label,args,roots in *.  repeat split;congruence.
 - intros x X. split;[apply (Wiring.either_side U);auto|].
   destruct (Wiring.part_right U x X). specialize (J x X).
   unfold label,args,roots in *.  repeat split;congruence.
 - intro x;apply (Wiring.either_side U).
Qed.
Lemma regroup_beside A C G E F S (a:graph_ok A) (f:graph_ok F) (g:graph_ok G) (s:graph_ok S)
 (P:beside A C G) (Q:beside C E F) (J:beside G E S) : beside A F S.
Proof.
 pose proof (whole_chain (whole_left P) (whole_left J)) as I.
 pose proof (whole_chain (whole_right P) (whole_left J)) as K.
 apply exact_sum;auto.
 - intros x X. destruct (part_cases Q x X) as [U|V].
   + destruct (whole_left Q _ U) as [_ [L [M N]]].
     destruct (K _ U) as [R [L' [M' N']]]. repeat split;congruence.
   + destruct (whole_right Q _ V) as [_ [L [M N]]].
     destruct (whole_right J _ V) as [R [L' [M' N']]]. repeat split;congruence.
 - intros x X Y. destruct (part_cases Q x Y) as [U|V].
   + exact (separate P g x X U).
   + exact (separate J s x (proj1 (whole_left P x X)) V).
 - intros x X. destruct (part_cases J x X) as [U|V].
   + destruct (part_cases P x U);[left;auto|right;apply (whole_left Q x H)].
   + right;apply (whole_right Q x V).
Qed.
Lemma sum_unique A C S T (P:beside A C S) (Q:beside A C T) : same_data S T.
Proof.
 split.
 - intro x. split;intros X;[destruct (part_cases P _ X) as [Y|Y] | destruct (part_cases Q _ X) as [Y|Y]].
   + apply (whole_left Q x Y).
   + apply (whole_right Q x Y).
   + apply (whole_left P x Y).
   + apply (whole_right P x Y).
 - intros x X. destruct (part_cases P _ X) as [Y|Y].
   + destruct (whole_left P _ Y) as [_ [L [M N]]], (whole_left Q _ Y) as [_ [L' [M' N']]].
     repeat split;congruence.
   + destruct (whole_right P _ Y) as [_ [L [M N]]], (whole_right Q _ Y) as [_ [L' [M' N']]].
     repeat split;congruence.
Qed.

(* Charges are local to the active operand. This includes charges
   accumulated at intermediate targets, even those later deleted. *)
Definition tally G W r x := length (filter (anc G W r) (args G x)).
Lemma price G W r : load G W r=vsum (verts G) (tally G W r).
Proof. exact (Transport.sum_heads (verts G) (args G) (anc G W r)). Qed.
Lemma charge_data A G W r (P:intact A G) (a:chain_ok A W) (g:chain_ok G W) x :
 live A x -> tally A W r x=tally G W r x.
Proof.
 intro X. assert (E:forall z, anc A W r z=anc G W r z).
 { intro z;apply equal_booleans. rewrite (anc_iff r z a),(anc_iff r z g);tauto. }
 unfold tally. rewrite (proj1 (proj2 (proj2 (P _ X)))).
 now rewrite (filter_ext _ _ E).
Qed.
Lemma no_price D C W (d:chain_ok D W) (c:graph_ok C) (N:avoids W C) r x :
 live C x -> tally D W r x=0 \/ args D x<>args C x.
Proof.
 intro X. destruct (list_eq_dec Nat.eq_dec (args D x) (args C x)) as [M|M];[left|auto].
 unfold tally. rewrite M.
 assert (Z:forall y, In y (args C x) -> anc D W r y=false).
 { intros y Y. pose proof (N y (closed_args c x y X Y)) as E.
   destruct (anc D W r y) eqn:A;auto. apply (anc_iff r y d) in A.
   destruct (split_reach A) as [t [T _]]. congruence. }
 revert Z;generalize (args C x). intros l. induction l;simpl;auto.
 intro K. rewrite K;auto.
Qed.
Lemma component_load A C G W (P:beside A C G) (c:graph_ok C)
 (a:chain_ok A W) (g:chain_ok G W) (N:avoids W C) r : load G W r=load A W r.
Proof.
 rewrite !price, <- (vsum_perm _ (proj1 P)),map_id,vsum_plus.
 replace (vsum (verts C) (tally G W r)) with 0.
 - rewrite Nat.add_0_r. symmetry. apply vsum_ext;apply charge_data;auto. now apply (whole_left P).
 - rewrite <- (vsum_zero (verts C)). apply vsum_ext. intros x X.
   destruct (no_price g c N r x X);[auto|].
   contradiction (H (eq_sym (proj1 (proj2 (proj2 (whole_right P x X)))))).
Qed.
Lemma outside_free A C G W (P:beside A C G) (g:graph_ok G) (w:legal A W) :
 avoids W C.
Proof.
 intros x X. destruct (W x) as [u|] eqn:Z;auto.
 contradiction (separate P g x (proj1 (w x u Z)) X).
Qed.
Lemma promoted A G W (P:intact A G) (V:chain_ok A W) : chain_ok G W.
Proof.
 split;[|apply V]. intros x y H. destruct (typed V x H) as [X [[a A0] Y]].
 destruct (P x X) as [X' [L _]]. split;[auto|]. split.
 - exists a. change (label G x=inr a). rewrite <- L;auto.
 - exact (proj1 (P y Y)).
Qed.
Lemma local_valid A C G W (P:beside A C G) (g:graph_ok G) (c:graph_ok C)
 (a:legal A W) : valid A W <-> valid G W.
Proof.
 pose proof (outside_free P g a) as N.
 split.
 - intros [A1 K]. pose proof (promoted (whole_left P) A1) as D. split;auto.
   intro r. rewrite (component_load P c A1 D N). destruct (in_dec Nat.eq_dec r (verts A)) as [R|R].
   + change (load A W r<=roots G r). rewrite <- (proj2 (proj2 (proj2 (whole_left P r R)))). apply K.
   + rewrite (load_zero r a R);lia.
 - intros [D K]. assert (A1:chain_ok A W) by (split;auto;apply D).
   split;auto. intros r. destruct (in_dec Nat.eq_dec r (verts A)) as [R|R].
   + change (load A W r<=roots A r). rewrite <- (component_load P c A1 D N). rewrite (proj2 (proj2 (proj2 (whole_left P r R)))). apply K.
   + rewrite (load_zero r a R);lia.
Qed.

Lemma local_sum A C G W (P:beside A C G) (g:graph_ok G) (c:graph_ok C) (a:graph_ok A)
 (w:valid A W) (v:valid G W) :
 beside (output A W) C (output G W).
Proof.
 pose proof (outside_free P g (typed (proj1 w))) as N.
 apply exact_sum;auto using output_ok.
 - intros x X. apply wire_live in X. destruct X as [X Z].
   destruct (whole_left P x X) as [U [L [T K]]]. split;[apply wire_live;auto|].
   split;[exact L|]. split.
   + change (map (resolve A W) (args A x)=map (resolve G W) (args G x)).
     rewrite T. apply map_ext;apply resolve_same;auto;[apply w|apply v].
   + change (roots A x-load A W x=roots G x-load G W x).
     rewrite (component_load P c (proj1 w) (proj1 v) N),K;auto.
 - intros x X. destruct (whole_right P x X) as [U [L [T K]]].
   split;[apply wire_live;auto|]. split;[exact L|]. split.
   + change (args C x=map (rho G W) (args G x)). rewrite <- T.
     rewrite <- (map_id (args C x)) at 1. apply map_ext_in. intros y Y.
     symmetry. apply unchanged,N. exact (closed_args c x y X Y).
   + change (roots C x=roots G x-load G W x).
     rewrite K,(component_load P c (proj1 w) (proj1 v) N).
     rewrite (load_zero x (typed (proj1 w)));[lia|]. intro Y;exact (separate P g x Y X).
 - intros x X Y. apply wire_live in X. exact (separate P g x (proj1 X) Y).
 - intros x X. apply wire_live in X. destruct X as [X Y].
   destruct (part_cases P _ X);[left;apply wire_live;auto|auto].
Qed.
Lemma data_intact A G (R:same_data A G) : intact A G.
Proof. intros x X. split; [apply R;auto|apply R;auto]. Qed.
Lemma change_order D G W (d:graph_ok D) (g:graph_ok G) (R:same_data D G)
 (a:valid D W) (f:coherent D W) :
 valid G W /\ coherent G W /\ same_data (output D W) (output G W).
Proof.
 pose proof (data_intact R) as P. pose proof (promoted P (proj1 a)) as A.
 assert (L:forall x, load D W x=load G W x).
 { intro x. rewrite !price. transitivity (vsum (verts D) (tally G W x)).
   - apply vsum_ext;exact (charge_data x P (proj1 a) A).
   - apply vsum_perm. apply NoDup_Permutation;[apply d|apply g|apply R]. }
 assert (B:same_data (output D W) (output G W)).
 { split.
   - intro x. rewrite !wire_live,(proj1 R);tauto.
   - intros x X. apply wire_live in X. destruct (proj2 R x (proj1 X)) as [I [J K]].
     split;[exact I|]. split.
     + change (map (resolve D W) (args D x)=map (resolve G W) (args G x)).
       rewrite J. apply map_ext;exact (resolve_same (proj1 a) A).
     + change (roots D x-load D W x=roots G x-load G W x). now rewrite L,K. }
 split.
 - split;auto. intro x. destruct (in_dec Nat.eq_dec x (verts D)) as [X|X].
   + change (load G W x<=roots G x). rewrite <- L,<- (proj2 (proj2 (proj2 R _ X))). apply a.
   + rewrite <- L,(load_zero x (typed (proj1 a)) X);lia.
 - split;[exact (transfer_coherent R B (proj1 a) A (resolve_same (proj1 a) A) f)|auto].
Qed.
Lemma local_coherence A C G W (P:beside A C G) (g:graph_ok G) (c:graph_ok C) (a:graph_ok A)
 (w:valid A W) (v:valid G W) (N:fresh_for A W C) (F:coherent A W) :
 coherent G W.
Proof.
 assert (K:forall x,keep W x=false -> live A x).
 { intros x X. apply Wiring.keep_iff in X. destruct X as [u U]. exact (proj1 (typed (proj1 w) x U)). }
 assert (L:forall x y, live G y -> label G x=label G y -> keep W x=false -> live A y).
 { intros x y Y E J. destruct (part_cases P _ Y) as [U|U];auto. exfalso.
   pose proof (K x J) as X. apply (N x y X (proj1 (Wiring.keep_iff W x) J) U).
   rewrite (proj1 (proj2 (whole_left P _ X))),(proj1 (proj2 (whole_right P _ U)));auto. }
 split.
 - intros x y X Y E. pose proof (L x y Y E) as I. pose proof (L y x X (eq_sym E)) as I'.
   destruct (keep W x) eqn:Q,(keep W y) eqn:R;auto;
     assert (U:live A x) by (auto);
     assert (V:live A y) by (auto);
     pose proof (proj1 F x y U V ltac:(rewrite (proj1 (proj2 (whole_left P _ U))),
             (proj1 (proj2 (whole_left P _ V)));auto)) as T;congruence.
 - intros x y X Y E M O. pose proof (K x M) as U. pose proof (K y O) as V.
   rewrite <- !(resolve_same (proj1 w) (proj1 v)).
   pose proof (intact_core (whole_left (local_sum P g c a w v))) as I.
   apply (transfer_bisim I I). apply (proj2 F);auto.
   rewrite (proj1 (proj2 (whole_left P _ U))),(proj1 (proj2 (whole_left P _ V)));auto.
Qed.
