(* Read the common routing table on either side of a physical product.
   Repeated residual context roots each get a separate address; all of
   these project to the same physical context vertex. *)
From Coq Require Import List Arith Bool Lia.
Require Import Sharing Indexed Interface Frames Stack Rows Joint Keys RowPlan
 BlockLoads BlockStage OccurrenceTrace OccurrencePresent OccurrencePairing.
Set Implicit Arguments.

Lemma unlift_old key z : back key (old z)=z.
Proof. unfold back. now rewrite even_l. Qed.
Lemma lift_landing key G B xs t x :
 landing G B xs (fun z=>z) t x -> landing G B xs (back key) (lift1 t) x.
Proof.
 intros [u [A V]]. exists u. split;[|exact V].
 destruct t as [n|z];[exact A|]. exact (eq_trans (unlift_old key z) A).
Qed.
Lemma nth_pair (b:pairs) n (N:n<length b) :
 exists v w,nth_error b n=Some (v,w).
Proof.
 rewrite <-nth_error_Some in N. destruct (nth_error b n) as [[x y]|];[eauto|contradiction].
Qed.
Lemma old_in C B b key x (X:live C x) (H:keep B x=true) :
 In (old x) (occupants C B b key).
Proof.
 apply in_or_app;left. apply in_map,filter_In;auto.
Qed.
Lemma outside_exists C B b key x (X:live C x) (H:keep B x=true) :
 exists z,In z (occupants C B b key) /\ back key z=x.
Proof.
 exists (old x);split;[apply old_in;auto|apply unlift_old].
Qed.

Section Register.
Context {C G:graph} {B V:board} {a b:pairs} {key:nat->address}.
Variable K:keys C G B V a b key.
Variable side:nat*nat->nat.
Variable diag:forall u,side (u,u)=u.
Lemma bank_projects n v w (N:nth_error b n=Some (v,w)) :
 owns_at (map side a) (back key) (bank key n) (side (v,w)).
Proof.
 pose proof (Keys.forwards K n N) as X.
 unfold bank. destruct (key n) as [k|z] eqn:H.
 - destruct X as [M _]. cbn [owns_at]. now rewrite nth_error_map,M.
 - destruct X as [_ [_ [_ [-> ->]]]]. cbn [owns_at]. unfold back.
   now rewrite odd_r,H,diag.
Qed.
Variable U:graph.
Variables (d:graph_ok U) (p:order_of U (map side b)).
Let P:=OccurrencePresent.present d p.
Lemma bank_out x (X:rooted P x) :
 exists t u, ledger b key (name P x)=Some (t,roots P x) /\
      owns_at (map side a) (back key) t u /\ bisim P U x u.
Proof.
 destruct (rooted_copy X) as [A J].
 rewrite length_map in J. destruct (nth_pair b J) as [v [w N]].
 exists (bank key (unit_name U x)),(side (v,w)).
 split.
 - unfold P;rewrite (present_single X).
   change (ledger b key (unit_name U x)=Some (bank key (unit_name U x),1)).
   unfold ledger;now rewrite (proj2 (Nat.ltb_lt _ _) J).
 - split;[apply bank_projects;auto|].
   assert (M:nth_error (map side b) (unit_name U x)=Some (side (v,w)))
     by now rewrite nth_error_map,N.
   rewrite A at 1. exact (proj2 (proj2 (present_at d p _ M))).
Qed.
Lemma bank_in n t k (H:ledger b key n=Some (t,k)) :
 exists y,rooted P y /\ name P y=n /\ roots P y=k.
Proof.
 unfold ledger in H. destruct (n <? length b) eqn:L;[|discriminate].
 inversion H;subst k. apply Nat.ltb_lt in L.
 exists (unit_copy U n). split.
 - apply copy_rooted. now rewrite length_map.
 - split;[apply copy_name|apply copy_root].
Qed.
End Register.

Section ReadRows.
Context {L R C G H:graph} {B V:board} {a b:pairs}
        {key:nat->address} {r:nat->choose_pair}.
Variables (O:BlockStage.operation L R C G H B V a)
 (N:BlockStage.residual C G H B V a b)
 (F:occurrence_face L R (map fst a) (map snd a))
 (K:keys C G B V a b key)
 (W:forall i,i<S(length a) -> @good_row L R C G H B V a i (r i)).
Let f:=makeplan L C B a b key r.

Lemma both_survive z (X:live C z) : keep B z=keep V z.
Proof.
 pose proof (routing O z X) as J. unfold keep,Wiring.keep.
 destruct (B z),(V z);try contradiction;reflexivity.
Qed.
Lemma live_occupant z (Z:In z (occupants C B b key)) :
 live C (back key z) /\ keep B (back key z)=true /\ keep V (back key z)=true.
Proof.
 apply in_app_or in Z. destruct Z as [Z|Z]; apply in_map_iff in Z; destruct Z as [x [<- M]];
 apply filter_In in M;destruct M as [X T].
 - rewrite unlift_old, <- (both_survive x X). auto.
 - apply in_seq in X. destruct (nth_pair b (n:=x) ltac:(lia)) as [v [w Y]].
   pose proof (Keys.forwards K _ Y) as J.
   unfold back. rewrite odd_r. destruct (key x);[discriminate|tauto].
Qed.

Theorem left_trace (d:graph_ok (output G B)) (p:order_of (output G B) (map fst b)) :
 trace L C G B (map fst a) (OccurrencePresent.present d p) f (back key) (entry r).
Proof.
 constructor.
 - intros x X. unfold retained. exact (remove_law x (left_board O) X).
 - intros i z I Z. destruct (live_occupant z Z) as [M [Y _]].
   split;[exact M|]. split;[exact Y|]. split;reflexivity.
 - intros i x I X T. exact (@outside_exists C B b key x X T).
 - intros i x l I X A M. apply lift_landing.
   destruct (proj2 (proj1 (W I)) l (proj1 (deleted_spec l (left_board O)) M))
       as [_ [U _]]. exact (U x X A).
 - intros i x I X. apply lift_landing.
   exact (proj1 (proj2 (proj1 (proj1 (W I)) x X))).
 - apply present_values.
 - intros x X. exact (@bank_out C G B V a b key K fst (fun _=>eq_refl) _ d p x X).
 - intros n t k T. exact (@bank_in b key fst _ d p n t k T).
Qed.
Theorem right_trace (d:graph_ok (output H V)) (p:order_of (output H V) (map snd b)) :
 trace R C H V (map snd a) (OccurrencePresent.present d p) f (back key) (entry r).
Proof.
 constructor.
 - intros x X. unfold retained. exact (remove_other O F x X).
 - intros i z I Z. destruct (live_occupant z Z) as [M [_ Y]].
   split;[exact M|]. split;[exact Y|]. split;reflexivity.
 - intros i x I X T. rewrite <-(both_survive x X) in T. exact (@outside_exists C B b key x X T).
 - intros i x l I X A M. apply lift_landing.
   destruct (proj2 (proj1 (W I)) l (proj1 (deleted_spec l (left_board O)) M))
       as [_ [_ U]]. exact (U x X A).
 - intros i x I X. apply lift_landing.
   exact (proj2 (proj2 (proj1 (proj1 (W I)) x X))).
 - apply present_values.
 - intros x X. exact (@bank_out C G B V a b key K snd (fun _=>eq_refl) _ d p x X).
 - intros n t k T. exact (@bank_in b key snd _ d p n t k T).
Qed.
End ReadRows.
