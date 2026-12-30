(* Individual root occurrences, Definitions 71, 73 and Lemma 87.
   Use the actual ordered graph operations and wire chains of Wiring.v.
   The symbols B and W denote an inner and outer board, respectively.
   A common list of pairs of vertices represents an occurrence bijection:
   its positions, even with repeated pairs, are the root names. *)
From Coq Require Import List Arith Lia Bool Permutation.
Require Import Wiring Sharing Sums Product CoherentStages ContextStage Indexed Interface FiniteStages StageSide.
Import ListNotations.
Set Implicit Arguments.

Definition flow G B z := Wiring.pred G z + Wiring.load G B z.
Definition arrives (W:board) z v :=
 match W z with Some u=>Nat.eqb u v | None=>false end.
Lemma arrives_spec W z v : arrives W z v=true <-> W z=Some v.
Proof.
 unfold arrives. destruct (W z);[rewrite Nat.eqb_eq|];intuition congruence.
Qed.
Definition slot G B V v w z :=
 if arrives B z v && arrives V z w then flow G B z else 0.
Definition block_load C G B V v w := vsum (verts C) (slot G B V v w).
(* The charge on the other side is block_load C G' V B w v. *)

Lemma ordered_pred G A z (g:graph_ok G) (a:chain_ok G A) (N:A z=None) :
 Wiring.pred (output G A) z=Wiring.pred G z+load G A z.
Proof.
 unfold Wiring.pred,load. rewrite (head_formula g (typed a)).
 rewrite count_filter,count_direct. apply partition_count; intro x.
 - rewrite !Nat.eqb_eq,(anc_iff z x a). split.
   + intro M. rewrite <- M. apply resolves.
   + intros T. apply terminal_unique;auto.
 - rewrite Nat.eqb_eq,(anc_iff z x a). intros ->. apply (free a).
Qed.
Lemma contract_flow G A V B z (g:graph_ok G) (b:chain_ok G B)
 (T:contracts G A V B) (N:A z=None) :
 flow (output G A) V z=flow G B z.
Proof.
 unfold flow. rewrite (ordered_pred z g (Wiring.first_ok b T) N).
 rewrite (ordered_budget z g b T N). unfold output. lia.
Qed.
Lemma join_inner_flow G A W z (a:chain_ok G A) (w:chain_ok (output G A) W)
 (N:A z<>None) : flow G (join A W) z=flow G A z.
Proof.
 unfold flow,load. f_equal. f_equal. apply filter_ext. intro x.
 apply equal_booleans. rewrite (anc_iff z x (join_ok a w)),(anc_iff z x a).
 split;intro R.
 - exact (to_deleted (typed w) R N).
 - exact (lift_reach (from_first A W) R).
Qed.

Lemma pred_local G K S z (P:beside G K S) (s:graph_ok S) (k:graph_ok K)
 (X:live G z) : Wiring.pred S z=Wiring.pred G z.
Proof.
 rewrite !pred_sum,<- (vsum_perm _ (proj1 P)),map_id,vsum_plus.
 rewrite <- (Nat.add_0_r (vsum (verts G)
    (fun y => count_occ Nat.eq_dec (args G y) z))).
 f_equal.
 - apply vsum_ext. intros x Y. rewrite (proj1 (proj2 (proj2 (whole_left P x Y))));auto.
 - rewrite <- (vsum_zero (verts K)). apply vsum_ext.
   intros x Y. rewrite <- (proj1 (proj2 (proj2 (whole_right P x Y)))).
   apply (proj1 (count_occ_not_In Nat.eq_dec _ _)). intro A.
   exact (separate P s z X (closed_args k x z Y A)).
Qed.
Lemma flow_data D G W z (d:graph_ok D) (g:graph_ok G) (R:same_data D G)
 (a:chain_ok D W) (b:chain_ok G W) : flow D W z=flow G W z.
Proof.
 assert (U:Permutation (verts D) (verts G)).
 { apply NoDup_Permutation;[apply d|apply g|apply R]. }
 unfold flow. f_equal.
 - rewrite !pred_sum,<- (vsum_perm (fun x => count_occ Nat.eq_dec (args G x) z) U).
   apply vsum_ext;intros x X;rewrite (proj1 (proj2 (proj2 R _ X)));auto.
 - rewrite !price,<- (vsum_perm _ U). apply vsum_ext.
   exact (charge_data z (data_intact R) a b).
Qed.

(* As in StageSide.v, G=L+C, J=(G_B)+K, S=G+K and Z=C+K.
   All four sums below have disjoint carriers. *)
Record layer L C K G J S Z B W H : Prop := {
 l_good: graph_ok L;
 k_good: graph_ok K;
 z_good: graph_ok Z;
 s_good: graph_ok S;
 inner_board: board_ok L C G B;
 outer_board: board_ok (output G B) K J W;
 context_sum: beside C K Z;
 full_sum: beside G K S;
 context_wires: forall x,H x=context_board C K B W x
}.
Definition restage S H B W := Wiring.transport S H (join B W).
Section Flow.
Context {L C K G J S Z:graph} {B W H:board}.
Variable P:layer L C K G J S Z B W H.
Let i:=inner_board P.
Let o:=outer_board P.
Let g:=proj1 (proj2 i).
Let j:=proj1 (proj2 o).
Let b:=proj1 (proj2 (proj2 i)).
Let w:=proj1 (proj2 (proj2 o)).
Let s:=s_good P.
Let k:=k_good P.
Let A:=full_sum P.
Let Y:=context_sum P.
Let T:=context_wires P.
Let promoted_b:=proj1 (local_valid A s k (typed (proj1 b))) b.
Let Q:=local_sum A s k g b promoted_b.
Let R:=sum_unique (proj1 o) Q.
Let D:=output_ok s promoted_b.
Let promoted_w:=proj1 (change_order j D R w (proj1 (proj2 (proj2 (proj2 o))))).
Let U:=restage S H B W.
Lemma stage_flow x (X:H x=None) :
 flow (output S H) U x=flow S (join B W) x.
Proof.
 apply contract_flow;auto.
 - exact (join_ok (proj1 promoted_b) (proj1 promoted_w)).
 - apply transport_contracts;exact (stages_sub (z_good P) s i o Y A T).
Qed.
Lemma old_flow x (X:live C x) (N:B x<>None) :
 H x=None /\ flow (output S H) U x=flow G B x.
Proof.
 assert (Z0:H x=None).
 { rewrite (through_C T x X). unfold keep,Wiring.keep. destruct (B x);congruence. }
 split;auto. rewrite (stage_flow Z0).
 rewrite (join_inner_flow x (proj1 promoted_b) (proj1 promoted_w) N).
 unfold flow. rewrite (component_load A k (proj1 b) (proj1 promoted_b)
                     (outside_free A s (typed (proj1 b)))).
 rewrite (pred_local x A s k (proj1 (whole_right (proj1 i) _ X)));auto.
Qed.
Lemma new_flow x v (X:live K x) (D1:W x=Some v) (L1:live L v) :
 H x=None /\ flow (output S H) U x=flow J W x.
Proof.
 assert (Z0:H x=None).
 { rewrite (through_K (z_good P) Y T x X),D1. unfold toward.
   destruct (has C v) eqn:V;auto. apply has_iff in V.
   contradiction (separate (proj1 i) g v L1 V). }
 split;auto. rewrite (stage_flow Z0).
 rewrite <- (contract_flow x s (join_ok (proj1 promoted_b) (proj1 promoted_w))
          (join_contracts (typed (proj1 promoted_w))) (clear_K s i A x X)).
 symmetry. exact (flow_data x j D R (proj1 w) (proj1 promoted_w)).
Qed.
Lemma old_slots x (X:live C x) (N:H x=None) : U x=B x.
Proof.
 apply (stage_on_C (l_good P) (z_good P) s i o Y A T);auto.
 apply wire_live;split;auto;apply (whole_left Y _ X).
Qed.
Lemma new_slots x (X:live K x) (N:H x=None) : U x=W x.
Proof.
 apply (stage_on_K (l_good P) (z_good P) s i o Y A T);auto.
 apply wire_live;split;auto;apply (whole_right Y _ X).
Qed.
Lemma survive_test v (V:live L v) :
 keep U v=andb (keep B v) (keep W v).
Proof.
 unfold U,restage,keep,Wiring.keep,Wiring.transport,join.
 rewrite (untouched_L (l_good P) (z_good P) s i o Y A T v V).
 destruct (B v),(W v);auto.
Qed.
End Flow.

Section Sides.
Context {L R C K G G' J J' S S' Z:graph} {B V W Y H:board}.
Variable P:layer L C K G J S Z B W H.
Variable Q:layer R C K G' J' S' Z V Y H.
Let U:=restage S H B W.
Let U':=restage S' H V Y.
Lemma old_charge x v w (X:live C x) :
 (if keep H x then slot (output S H) U U' v w x else 0)=slot G B V v w x.
Proof.
 destruct (H x) eqn:N.
 - destruct (arrives B x v) eqn:T.
   + apply arrives_spec in T. destruct (old_flow P x X ltac:(congruence)) as [N1 _]. congruence.
   + unfold slot,keep,Wiring.keep. rewrite N,T;reflexivity.
 - unfold slot,arrives,keep,Wiring.keep,U,U'. rewrite N,(old_slots P x X N),(old_slots Q x X N).
   destruct (B x) as [a|] eqn:F;auto.
   rewrite (proj2 (old_flow P x X ltac:(congruence)));auto.
Qed.
Lemma new_charge x v w (X:live K x) (L1:live L v) :
 (if keep H x then slot (output S H) U U' v w x else 0)=slot J W Y v w x.
Proof.
 destruct (H x) eqn:N.
 - destruct (arrives W x v) eqn:T.
   + apply arrives_spec in T. destruct (new_flow P x X T L1) as [N1 _]. congruence.
   + unfold slot,keep,Wiring.keep. rewrite N,T;reflexivity.
 - unfold slot,keep,Wiring.keep,U,U'. rewrite N.
   destruct (arrives W x v) eqn:F.
   + pose proof F as F'. apply arrives_spec in F'.
     rewrite (proj2 (new_flow P x X F' L1)).
     unfold arrives in *. rewrite (new_slots P x X N),(new_slots Q x X N),F;auto.
   + unfold arrives in *. rewrite (new_slots P x X N),F;auto.
Qed.
Theorem block_additivity v w (L1:live L v) :
 block_load (output Z H) (output S H) U U' v w =
 block_load C G B V v w + block_load K J W Y v w.
Proof.
 unfold block_load.
 unfold output,verts at 1. cbn [wired names]. fold keep. fold verts.
 rewrite vsum_filter,<- (vsum_perm _ (proj1 (context_sum P))),map_id,vsum_plus.
 f_equal;apply vsum_ext;intros x X;[apply old_charge|apply new_charge];auto.
Qed.
End Sides.

(* The matrix of a named root pairing and its change at each step.
   "preserved" only mentions original nonempty blocks. The context
   part is pinned to the diagonal by "descends". *)
Definition matrix := nat -> nat -> nat.
Definition on_graphs (D E:graph) (m:matrix) :=
 forall v w, 0<m v w -> live D v /\ live E w.
Definition descends (C:graph) (m n:matrix) :=
 forall v w, 0<n v w -> 0<m v w \/ (live C v /\ v=w).
Definition in_blocks (C:graph) (B V:board) (m:matrix) :=
 forall z,live C z -> match B z,V z with
  | None,None=>True
  | Some v,Some w=>0<m v w
  | _,_=>False end.
Definition budgets C G G' B V (m:matrix) :=
 forall v w, block_load C G B V v w<=m v w /\ block_load C G' V B w v<=m v w.
Definition remains C G B V m v w :=
 if keep B v then m-block_load C G B V v w else 0.
Definition preserved_blocks C G G' B V (m n:matrix) :=
 forall v w, 0<m v w ->
 n v w=remains C G B V (m v w) v w /\
 n v w=remains C G' V B (m v w) w v.

Lemma empty_block C G G' B V m v w (M:in_blocks C B V m) (N:m v w=0) :
 block_load C G B V v w=0 /\ block_load C G' V B w v=0.
Proof.
 assert (T:forall x,live C x -> arrives B x v && arrives V x w=false).
 { intros x X. destruct (arrives B x v) eqn:I;auto.
   destruct (arrives V x w) eqn:J;auto.
   apply arrives_spec in I,J. specialize (M x X). rewrite I,J in M. lia. }
 unfold block_load. split;rewrite <- (vsum_zero (verts C));apply vsum_ext;intros x X;
   unfold slot;[rewrite T|rewrite andb_comm,T];auto.
Qed.
Lemma never_pattern L C G B x (I:board_ok L C G B) (X:live L x) : ~live C x.
Proof. exact (separate (proj1 I) (proj1 (proj2 I)) x X). Qed.

Section StagedPairs.
Context {L R C K G G' J J' S S' Z:graph} {B V W Y H:board}.
Variable P:layer L C K G J S Z B W H.
Variable Q:layer R C K G' J' S' Z V Y H.
Let U:=restage S H B W.
Let U':=restage S' H V Y.
Let F:=output Z H.
Let T:=output S H.
Let T':=output S' H.
Context {m n p:matrix}.
Variable base:on_graphs L R m.
Variable ib:in_blocks C B V m.
Variable ob:in_blocks K W Y n.
Variable ic:budgets C G G' B V m.
Variable oc:budgets K J J' W Y n.
Variable tr:descends C m n.
Variable cut:preserved_blocks C G G' B V m n.
Lemma staged_attaches : in_blocks F U U' m.
Proof.
 intros x X. pose proof (proj1 (wire_live Z H x) X) as [Z1 N].
 destruct (part_cases (context_sum P) x Z1) as [C1|K1].
 - unfold U,U'. rewrite (old_slots P x C1 N),(old_slots Q x C1 N). apply ib;auto.
 - unfold U,U'. rewrite (new_slots P x K1 N),(new_slots Q x K1 N).
   specialize (ob x K1). destruct (W x) as [v|] eqn:I,(Y x) as [w|] eqn:J1;auto.
   destruct (@tr v w ob) as [A|[A _]];auto. exfalso.
   pose proof (K_attachment (z_good P) (inner_board P) (outer_board P) (context_sum P) (context_wires P) x X K1 I) as R1. exact (never_pattern v (inner_board P) (proj1 R1) A).
Qed.
Lemma staged_budgets : budgets F T T' U U' m.
Proof.
 intros v w. destruct (Nat.eq_dec (m v w) 0) as [Z0|N].
 - destruct (empty_block T T' v w staged_attaches Z0). lia.
 - assert (A:0<m v w) by lia. destruct (@base v w A) as [X Y1].
   unfold F,T,T',U,U'. rewrite (block_additivity P Q v w X),
                                   (block_additivity Q P w v Y1).
   destruct (@cut v w A) as [I I']. unfold remains in I,I'.
   specialize (ic v w). specialize (oc v w). destruct (keep B v),(keep V w);lia.
Qed.

Lemma not_in_K v (X:live L v) : ~live K v.
Proof.
 intro M. eapply (separate (full_sum P) (s_good P) v).
 apply (whole_left (proj1 (inner_board P)) v X). exact M.
Qed.
Variable ot:descends K n p.
Variable step:preserved_blocks K J J' W Y n p.
Lemma staged_residues : preserved_blocks F T T' U U' m p.
Proof.
 intros v w A. destruct (@base v w A) as [X Y1].
 assert (D:p v w=remains K J W Y (n v w) v w /\
           p v w=remains K J' Y W (n v w) w v).
 { destruct (Nat.eq_dec (n v w) 0) as [E|E];[|apply step;lia].
   assert (M:p v w=0).
   { destruct (Nat.eq_dec (p v w) 0) as [Z0|Z0];auto.
     destruct (@ot v w ltac:(lia)) as [O|[O _]];[lia|contradiction (not_in_K v X O)]. }
   unfold remains. rewrite M,E. destruct (keep W v),(keep Y w);auto. }
 destruct (@cut v w A) as [I I'].
 unfold F,T,T',U,U',remains in *.
 rewrite (block_additivity P Q v w X),(block_additivity Q P w v Y1),
         (survive_test P v X),(survive_test Q w Y1).
 split.
 - destruct (keep B v),(keep W v);cbn [andb];lia.
 - destruct (keep V w),(keep Y w);cbn [andb];lia.
Qed.

Hypothesis outer_domains : on_graphs (output J W) (output J' Y) p.
Variable guard:fresh_for G B K.
Let sd:=stage_side (l_good P) (k_good P) (z_good P) (s_good P)
 (inner_board P) (outer_board P) (context_sum P) (full_sum P) guard (context_wires P).
Lemma staged_traces : descends F m p.
Proof.
 intros v w A. assert (L1:live T v).
 { apply (proj1 (wire_live T U v)),(proj1 (stage_result sd)).
   exact (proj1 (@outer_domains v w A)). }
 assert (Z1:live Z v -> live F v).
 { intro M. apply wire_live;split;auto. exact (proj2 (proj1 (wire_live S H v) L1)). }
 destruct (@ot v w A) as [D|[D E]].
 - destruct (@tr v w D) as [I|[I E]];auto.
   right;split;auto. apply Z1,(whole_left (context_sum P) v I).
 - right;split;auto. apply Z1,(whole_right (context_sum P) v D).
Qed.
End StagedPairs.
