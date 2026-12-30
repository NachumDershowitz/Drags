From Coq Require Import List Arith Lia Bool.
Require Import Sharing Indexed Interface Frames Draw Single Stack
 Inner OccurrencePairing OccurrencePresent OccurrenceTrace OccurrenceSound
 BlockLoads BlockStage Joint BlockWitness Keys Rows RowPlan Choices.
Set Implicit Arguments.
Section Actual.
Context {L R C G H:graph} {B V:board} {a b:pairs}
 {key:nat->address} {r:nat->choose_pair}.
Variable O:BlockStage.operation L R C G H B V a.
Variable K:keys C G B V a b key.
Variable W:forall i,i<S (length a) -> @good_row L R C G H B V a i (r i).
Let f:=makeplan L C B a b key r.
Lemma old_member z (Z:live C z) (M:keep B z=true) : In (old z) (occupants C B b key).
Proof. apply in_or_app;left;apply in_map,filter_In;auto. Qed.
Lemma bound_out i t : target a C B V t -> outside_target f i (lift1 t).
Proof. destruct t;[intro;exact I|intros [X [Y _]];apply old_member;auto]. Qed.
Lemma edge_targets i x :
 i<count f -> live C x -> outside_target f i (entry r i x).
Proof. intros J T. apply bound_out. exact (proj1 (proj1 (proj1 (@W i J)) x T)). Qed.
Lemma label_targets i t :
 i<count f -> remove_label f t=true -> outside_target f i (redirect f i t).
Proof.
 intros J T. apply bound_out. exact (proj1 (proj2 (proj1 (@W i J)) t
    (proj1 (deleted_spec t (left_board O)) T))).
Qed.
Variable d:graph_ok L.
Variable l:order_of L (map fst a).
Let D:=OccurrencePresent.present d l.
Lemma witnessed n (N:n<length a) (Y:@row_needed C G B V a n) : witness_at f D n.
Proof.
 assert (I:n<S (length a)) by lia.
 destruct (proj2 (@W n I) Y) as [[z [Z [x [X E]]]]|[t [T [P E]]]].
 - exists n. split;[exact I|]. left;exists (old z).
   assert (A:keep B z=true).
   { destruct (label C z) as [k|k] eqn:L0.
     - destruct (B z) as [u|] eqn:J;[|apply keep_iff;auto].
       destruct (Wiring.typed (proj1 (proj1 (proj2 (proj2 (left_board O))))) _ J)
        as [_ [[c M] _]].
       change (label G z=inr c) in M. rewrite (proj2 (part_right (proj1 (left_board O)) z Z)) in M.
       congruence.
     - rewrite (leaf (common_good O) _ Z L0) in X. contradiction. }
   split;[apply old_member;auto|].
   change (In (inl n) (map (entry r n) (args C (back key (old z))))).
   unfold back;rewrite even_l. apply in_map_iff;exists x. split;auto.
   unfold entry,route_to. rewrite E. reflexivity.
 - exists n. split;[exact I|]. right. exists t. split;[exact T|]. split.
   + apply present_positive;auto.
   + change (lift1 (snd (r n) t)=inl n). rewrite E;auto.
Qed.
Theorem supported_rows : supported f D.
Proof.
 intros x X U. pose proof (rooted_copy X) as [A J].
 set (i:=unit_name L x) in *.
 rewrite length_map in J.
 assert (Z:exists v w, nth_error a i=Some (v,w)).
 { apply nth_error_Some in J. destruct (nth_error a i) as [[v w]|];[eauto|contradiction]. }
 destruct Z as [v [w Y]].
 assert (M:keep B v=true).
 { rewrite A in U. change (retained f (label L (project L (map fst a) (unit_copy L i)))=true) in U.
   assert (E:nth_error (map fst a) i=Some v) by (rewrite nth_error_map,Y;auto).
   rewrite copy_project,(nth_error_nth _ _ 0 E) in U.
   pose proof (remove_law v (left_board O) (root_live l v (nth_error_In _ _ E))) as Z.
   now rewrite <- Z. }
 destruct (@counted _ _ _ _ _ _ _ K i v w Y M) as [[j [Hj K0]]|Loss].
 - left. exists j. change (ledger b key j=Some (inl i,roots D x)).
   unfold D;rewrite (@present_single L (map fst a) d l x X). unfold ledger,bank.
   rewrite (proj2 (Nat.ltb_lt _ _) Hj),K0. reflexivity.
 - right. apply witnessed;auto. exists v,w;auto.
Qed.
End Actual.
