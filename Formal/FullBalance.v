(* All pattern sprouts are wired. No balance assumption on the rule. *)
From Coq Require Import List Arith Bool Lia.
Require Import Wiring Sharing Indexed Interface RootMaps Protocol NamedWeakening
 Sums Product FiniteStages Balance OccurrencePairing OccurrencePresent
 BlockLoads BlockStage BlockCounts BlockBalance OrderBridge.
Set Implicit Arguments.

Definition all_bound (D:graph) (W:board) :=
 forall x l, live D x -> label D x=inr l -> W x<>None.

Definition sprout_at D x l := live D x /\ label D x=inr l.

Lemma sprout_from_context D C G W (S:board_ok D C G W)
 (T:all_bound D W) x l :
 sprout_at (output G W) x l <-> sprout_at C x l /\ W x=None.
Proof.
 unfold sprout_at. rewrite wire_live.
 change ((live G x /\ W x=None) /\ label G x=inr l <->
         (live C x /\ label C x=inr l) /\ W x=None).
 split.
 - intros [[X K] A]. destruct (part_cases (proj1 S) x X) as [Y|Y].
   + exfalso. apply (T x l Y);[rewrite <- (proj2 (part_left (proj1 S) x Y));auto|auto].
   + rewrite (proj2 (part_right (proj1 S) x Y)) in A. auto.
 - intros [[Y A] K]. destruct (part_right (proj1 S) x Y) as [X E].
   repeat split;congruence.
Qed.

Lemma same_passive L R C G H B V a (O:operation L R C G H B V a)
 x (X:live C x) : B x=None <-> V x=None.
Proof.
 pose proof (routing O x X) as K. destruct (B x),(V x);intuition congruence.
Qed.

Theorem same_sprouts L R C G H B V a (O:operation L R C G H B V a)
 (T:all_bound L B) (T':all_bound R V) x l :
 sprout_at (output G B) x l <-> sprout_at (output H V) x l.
Proof.
 rewrite (sprout_from_context (left_board O) T x l),
    (sprout_from_context (right_board O) T' x l).
 split;intros [[X K] Y];split;[split;assumption|exact (proj1 (same_passive O x X) Y)|split;assumption|exact (proj2 (same_passive O x X) Y)].
Qed.

Lemma context_indegree D C G W (S:board_ok D C G W) (d:graph_ok D)
 x (X:live C x) (U:W x=None) :
 Wiring.pred (output G W) x+roots (output G W) x=Wiring.pred C x+roots C x.
Proof.
 destruct S as [P [g [A _]]].
 destruct (whole_right P x X) as [Y [_ [_ F]]].
 rewrite (pred_plus g A x ltac:(apply wire_live;auto)).
 rewrite (pred_local x (beside_flip P) g d X),F. reflexivity.
Qed.

(* This sharp invariant for ordinary applications needs no residual data. *)
Theorem same_sprout_indegree L R C G H B V a
 (O:operation L R C G H B V a) (T:all_bound L B) x l
 (U:sprout_at (output G B) x l) :
 Wiring.pred (output G B) x+roots (output G B) x=
 Wiring.pred (output H V) x+roots (output H V) x.
Proof.
 apply (sprout_from_context (left_board O) T) in U.
 destruct U as [[X _] K].
 rewrite (context_indegree (left_board O) (left_good O) x X K).
 symmetry. apply (context_indegree (right_board O) (right_good O) x X).
 apply (same_passive O x X);auto.
Qed.

Lemma context_profile L R C G H B V a b
 (O:operation L R C G H B V a) (N:residual C G H B V a b)
 x (X:live C x) (K:B x=None) :
 roots (output G B) x=roots (output H V) x /\
 Wiring.pred (output G B) x=Wiring.pred (output H V) x.
Proof.
 pose proof (proj1 (same_passive O x X) K) as K'.
 assert (U:live (output G B) x).
 { apply wire_live;split;[exact (proj1 (part_right (proj1 (left_board O)) x X))|auto]. }
 assert (U':live (output H V) x).
 { apply wire_live;split;[exact (proj1 (part_right (proj1 (right_board O)) x X))|auto]. }
 pose proof (proj2 (check_residual O N) x X) as E. unfold val in E.
 rewrite (proj2 (has_iff _ x) U),(proj2 (has_iff _ x) U') in E.
 split;auto.
 pose proof (context_indegree (left_board O) (left_good O) x X K).
 pose proof (context_indegree (right_board O) (right_good O) x X K').
 lia.
Qed.

Lemma toll_passive D C G W (S:board_ok D C G W) (T:all_bound D W) l :
 toll (output G W) l =
 Wiring.vsum (verts C)
   (fun x=>if keep W x then if spr C l x then Wiring.pred (output G W) x else 0 else 0).
Proof.
 destruct S as [P [g [A _]]]. rewrite (toll_pred l (output_ok g A)).
 change (Wiring.vsum (filter (keep W) (verts G))
  (fun x=>if spr G l x then Wiring.pred (output G W) x else 0)= Wiring.vsum (verts C) (fun x=>if keep W x then if spr C l x then Wiring.pred (output G W) x else 0 else 0)).
 rewrite vsum_filter,<- (vsum_perm _ (proj1 P)),map_id,vsum_plus.
 rewrite <- (Nat.add_0_l (Wiring.vsum (verts C)
   (fun x=>if keep W x then if spr C l x then Wiring.pred (output G W) x else 0 else 0))).
 f_equal.
 - rewrite <- (Wiring.vsum_zero (verts D)). apply Wiring.vsum_ext.
   intros x X. destruct (keep W x) eqn:K;auto. apply keep_iff in K.
   unfold spr. rewrite (proj2 (part_left P x X)). destruct tag_eq as [J|J];auto.
   contradiction (T x l X J K).
   all: apply Wiring.vsum_zero.
 - apply Wiring.vsum_ext. intros x X. unfold spr. rewrite (proj2 (part_right P x X)). auto.
Qed.

Theorem total_application_balanced L R C G H B V a b
 (O:operation L R C G H B V a) (N:residual C G H B V a b)
 (T:all_bound L B) (T':all_bound R V) :
 occurrence_balance (output G B) (output H V) b.
Proof.
 split;[exact (identified N)|]. split.
 - intros x y M l. change (label G x=inr l <-> label H y=inr l).
   destruct (@trace_back _ _ _ _ _ _ _ N _ _ M) as [A|[X ->]].
   + destruct (@locations _ _ _ (pos O) x y A) as [X Y].
     destruct (@locations _ _ _ (identified N) x y M) as [U U'].
     apply wire_live in U,U'.
     rewrite (proj2 (part_left (proj1 (left_board O)) _ X)),
       (proj2 (part_left (proj1 (right_board O)) _ Y)).
     split;intro K;exfalso;[exact (T x l X K (proj2 U))|exact (T' y l Y K (proj2 U'))].
   + rewrite (proj2 (part_right (proj1 (left_board O)) _ X)),
       (proj2 (part_right (proj1 (right_board O)) _ X)). reflexivity.
 - intro l. rewrite (toll_passive (left_board O) T l),(toll_passive (right_board O) T' l).
   apply Wiring.vsum_ext. intros x X.
   assert (K:keep B x=keep V x).
   { apply equal_booleans. rewrite !keep_iff. apply (same_passive O x X). }
   rewrite <- K. destruct (keep B x) eqn:U;auto. apply keep_iff in U.
   rewrite (proj2 (context_profile O N x X U)). auto.
Qed.
