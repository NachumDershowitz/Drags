(* Whole-fiber root maps embed into the occurrence model. This keeps
   actual graphs and boards, including the intermediate wire targets. *)
From Coq Require Import List Arith Bool Lia Permutation.
Require Import Wiring Sharing Indexed Interface RootMaps Sums Product FiniteStages
 OccurrencePairing BlockLoads BlockStage BlockCounts OrderBridge.
Set Implicit Arguments.

Definition whole (D E:named) a := positions D E a /\
 forall x y,0<mult a x y <-> mates D E x y.
Definition old_names D E := map (fun x=>(x,RootMaps.transport D E x)) (owners D).
Lemma left_old (D E:named) : numbering D (map fst (old_names D E)).
Proof.
 unfold old_names. rewrite map_map,map_id. apply ordered_numbering;[apply well|apply Permutation_refl].
Qed.
Lemma names_here D E (A:aligned D E) x y :
 0<mult (old_names D E) x y <-> mates D E x y.
Proof.
 assert (Z:In x (owners D) <-> rooted D x).
 { rewrite count_occ_In with (eq_dec:=Nat.eq_dec).
   rewrite (@ordered_numbering D (owners D) (well D) (Permutation_refl _) x).
   unfold val,rooted. destruct (has D x) eqn:T.
   - apply has_iff in T;tauto.
   - split;[lia|intros [V _];apply has_iff in V;congruence]. }
 split.
 - intro M. apply (proj2 (count_occ_In pair_eq _ _)) in M.
   apply in_map_iff in M. destruct M as [u [T J]]. inversion T;subst. apply per_root;auto. apply Z;auto.
 - intro M. apply positive_pair. unfold old_names.
   rewrite (mate_unique M (per_root A (proj1 M))). apply in_map_iff. exists x;split;auto. apply Z;exact (proj1 M).
Qed.
Lemma match_row (D E:named) a x y (L:numbering D (map fst a))
 (F:forall x y,0<mult a x y -> mates D E x y)
 (M:mates D E x y) : mult a x y=roots D x.
Proof.
 assert (H:forall v w,In (v,w) a -> live E w).
 { intros v w T. exact (proj1 (proj1 (proj2 (F _ _ (positive_pair _ _ _ T))))). }
 transitivity (vsum (verts E) (mult a x)).
 - symmetry. apply (@vsum_pick (verts E) y _ _ (once (well E)) (proj1 (proj1 (proj2 M))));auto.
   intros z _ N. destruct (Nat.eq_dec (mult a x z) 0);auto.
   contradiction (N (mate_unique M (F x z ltac:(lia)))).
 - rewrite (count_row a x (well E) H),L. unfold val.
   rewrite (proj2 (has_iff _ _) (proj1 (proj1 M)));auto.
Qed.
Lemma right_old D E (A:aligned D E) : numbering E (map snd (old_names D E)).
Proof.
 intro y. rewrite <- flip_fst,<- (count_row _ _ (well D)).
 - unfold val. destruct (has E y) eqn:X.
   + apply has_iff in X. destruct (Nat.eq_dec (roots E y) 0) as [Z|Z].
     * rewrite Z. apply vsum_none. intros u _. rewrite flip_count.
       destruct (Nat.eq_dec (mult (old_names D E) u y) 0);auto.
       pose proof (proj2 (proj1 (proj2 (proj1 (names_here A u y) ltac:(lia)))));lia.
     * destruct (proj2 A y (conj X (proj1 (Nat.neq_0_lt_0 _) Z))) as [x M].
       apply (@vsum_pick (verts D) x _ _ (once (well D)) (proj1 (proj1 M))).
       -- rewrite flip_count,(@match_row D E _ _ _ (left_old D E) (fun u v=>proj1 (names_here A u v)) M).
          exact (proj2 (proj2 (proj2 M))).
       -- intros z _ N. rewrite flip_count.
          destruct (Nat.eq_dec (mult (old_names D E) z y) 0);auto.
          contradiction (N (mate_unique (mate_rev M) (mate_rev (proj1 (names_here A z y) ltac:(lia))))).
   + apply vsum_none. intros u _. rewrite flip_count.
     destruct (Nat.eq_dec (mult (old_names D E) u y) 0);auto.
     pose proof (proj1 (proj1 (proj2 (proj1 (names_here A u y) ltac:(lia))))) as V.
     apply has_iff in V;congruence.
 - intros u v I. pose proof (positive_pair _ _ _ I) as T. rewrite flip_count in T.
   exact (proj1 (proj1 (proj1 (names_here A _ _) T))).
Qed.
Theorem as_occurrences D E (A:aligned D E) : whole D E (old_names D E).
Proof. split;[split;[apply left_old|apply right_old;auto]|apply names_here;auto]. Qed.


Lemma reverse_whole D E a (A:whole D E a) : whole E D (transpose a).
Proof.
 destruct A as [[L R] F]. split;[unfold positions;rewrite flip_fst,flip_snd;auto|].
 intros x y. rewrite flip_count,F. split;apply mate_rev.
Qed.
Definition routes (D E:named) C (B V:board) :=
 forall z x,live C z -> B z=Some x -> exists y,V z=Some y /\ mates D E x y.
Lemma old_load D E C G B V x y (b:board_ok (graph_of D) C G B) (c:graph_ok C)
 (R:routes D E C B V) (M:mates D E x y) :
 block_load C G B V x y=load G B x.
Proof.
 unfold block_load. rewrite <- (wire_totals b c x (proj1 (proj1 M))).
 apply vsum_ext. intros z Z. unfold slot. destruct (arrives B z x) eqn:T;auto.
 apply arrives_spec in T. destruct (R z x Z T) as [u [U F]].
 rewrite <- (mate_unique M F) in U. rewrite (proj2 (arrives_spec _ _ _) U);auto.
Qed.
Lemma old_charge (D E:named) C G B V a x y (b:board_ok D C G B) (c:graph_ok C)
 (A:whole D E a) (R:routes D E C B V) (M:mates D E x y) :
 block_load C G B V x y<=mult a x y /\
 remains C G B V (mult a x y) x y=val (output G B) x.
Proof.
 pose proof (proj1 (proj1 M)) as X.
 destruct (whole_left (proj1 b) _ X) as [I [_ [_ L]]].
 rewrite (old_load b c R M),(@match_row D E a x y (proj1 (proj1 A)) (fun u v=>proj1 (proj2 A u v)) M),L.
 split;[apply (proj2 (proj1 (proj2 (proj2 b))))|].
 unfold remains,val. rewrite (old_load b c R M).
 destruct (keep B x) eqn:T.
 - rewrite (proj2 (has_iff _ _) (proj2 (output_live _ _ _) (conj I T)));auto.
 - destruct (has (output G B) x) eqn:U;auto. apply has_iff,output_live in U;destruct U;congruence.
Qed.
Lemma unchanged (D E P Q:named) C G B b x y
 (L:board_ok D C G B) (P0:graph_of P=output G B)
 (U:aligned P Q) (I:forall u v,mates P Q u v -> mates D E u v \/ (live C u /\ u=v))
 (F:whole P Q b) (M:mates D E x y) :
 mult b x y=val (output G B) x.
Proof.
 rewrite <- P0. unfold val.
 destruct (has P x) eqn:A.
 - apply has_iff in A. destruct (Nat.eq_dec (roots P x) 0) as [Z|Z].
   + destruct (Nat.eq_dec (mult b x y) 0);[lia|].
     pose proof (proj2 (proj1 (proj1 (proj2 F x y) ltac:(lia))));lia.
   + destruct (proj1 U x (conj A (proj1 (Nat.neq_0_lt_0 _) Z))) as [t T].
     destruct (I x t T) as [J|[J _]].
     * rewrite (mate_unique M J). exact (@match_row P Q b x t (proj1 (proj1 F)) (fun u v=>proj1 (proj2 F u v)) T).
     * contradiction (never_pattern _ L (proj1 (proj1 M)) J).
 - destruct (Nat.eq_dec (mult b x y) 0);auto.
   pose proof (proj1 (proj1 (proj1 (proj2 F x y) ltac:(lia)))) as Y; apply has_iff in Y;congruence.
Qed.


Theorem whole_extension D E P Q C G H B V f a b
 (X:extension D E P Q C G H B V f) (A:whole D E a) (F:whole P Q b) :
 operation D E C G H B V a /\ BlockStage.residual C G H B V a b.
Proof.
 destruct X as [c d e M T [J K] P0 Q0 U I].
 assert (L:routes D E C B V).
 { intros z x Z W. exists (f x). split;[rewrite (K z Z),W;auto|].
   apply T;exact (proj2 (proj2 (proj2 (proj2 (proj2 d)))) _ _ Z W). }
 assert (R:routes E D C V B).
 { intros z y Z W. rewrite (K z Z) in W. destruct (B z) eqn:Y;[|discriminate].
   inversion W;subst. exists n;split;auto. apply mate_rev,T.
   exact (proj2 (proj2 (proj2 (proj2 (proj2 d)))) _ _ Z Y). }
 assert (J0:in_blocks C B V (mult a)).
 { intros z Z. rewrite (K z Z). destruct (B z) eqn:Y;[|exact Logic.I].
   apply (proj2 A),T;exact (proj2 (proj2 (proj2 (proj2 (proj2 d)))) _ _ Z Y). }
 assert (H1:forall x y,mates D E x y ->
   (block_load C G B V x y<=mult a x y /\ remains C G B V (mult a x y) x y=val (output G B) x) /\
   (block_load C H V B y x<=mult a x y /\ remains C H V B (mult a x y) y x=val (output H V) y)).
 { intros x y Z. split;[exact (old_charge d c A L Z)|].
   pose proof (old_charge e c (reverse_whole A) R (mate_rev Z)) as Y.
   rewrite flip_count in Y;exact Y. }
 split.
 - constructor;auto using well;[exact (proj1 A)|].
   intros x y. destruct (Nat.eq_dec (mult a x y) 0) as [Z|Z].
   + destruct (@empty_block C G H B V _ _ _ J0 Z);split;lia.
   + destruct (H1 x y (proj1 (proj2 A x y) ltac:(lia))) as [[Y _] [Y' _]];auto.
 - constructor.
   + rewrite <-P0,<-Q0;exact (proj1 F).
   + intros x y H0. rewrite (proj2 A). apply I,(proj2 F);auto.
   + intros x y N. apply (proj2 A) in N. destruct (H1 _ _ N) as [[_ Z] [_ Z']].
     rewrite Z,Z'. split;[exact (unchanged d P0 U I F N)|].
     assert (R0:aligned Q P).
     { destruct U as [U1 U2]. split;intros u H0;[destruct (U2 u H0)|destruct (U1 u H0)];eauto using mate_rev. }
     assert (I0:forall x y,mates Q P x y -> mates E D x y \/ (live C x /\ x=y)).
     { intros u v K0. destruct (I _ _ (mate_rev K0)) as [Z0|[Z0 ->]];eauto using mate_rev. }
     pose proof (unchanged e Q0 R0 I0 (reverse_whole F) (mate_rev N)) as Y.
     rewrite flip_count in Y;exact Y.
Qed.

Corollary legacy_step D E P Q C G H B V f
 (X:extension D E P Q C G H B V f) :
 operation D E C G H B V (old_names D E) /\
 BlockStage.residual C G H B V (old_names D E) (old_names P Q).
Proof.
 exact (whole_extension X (as_occurrences (paired X)) (as_occurrences (Indexed.residual X))).
Qed.


