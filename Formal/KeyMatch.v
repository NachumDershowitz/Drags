(* Recover a choice of retained names from residual multiplicities.
   Within each nonempty block of the input, the kth output occurrence
   gets the kth input name. Outside the input all pairs are diagonal,
   and several output occurrences can have the same context vertex. *)
From Coq Require Import List Arith Lia.
Require Import Sharing Product Frames BlockLoads BlockStage Keys.
Import ListNotations.
Set Implicit Arguments.

Fixpoint block_rank (xs:pairs) (p:nat*nat) (i:nat) : nat :=
 match xs,i with
 | x::tl,S j=>if pair_eq x p then S (block_rank tl p j) else block_rank tl p j
 | _,_=>0
 end.
Fixpoint block_index (xs:pairs) (p:nat*nat) (k:nat) : nat :=
 match xs with
 | []=>0
 | x::tl=>if pair_eq x p then
    match k with 0=>0 | S t=>S (block_index tl p t) end
   else S (block_index tl p k)
 end.

Lemma block_rank_ok xs p i (A:nth_error xs i=Some p) :
 block_rank xs p i<count_occ pair_eq xs p /\
 block_index xs p (block_rank xs p i)=i.
Proof.
 revert i A. induction xs as [|q tl IH];intros [|i] A;cbn in A;try discriminate.
 - inversion A;subst. cbn. destruct (pair_eq p p);[auto with arith|congruence].
 - destruct (IH i A) as [T V]. cbn. destruct (pair_eq q p);cbn;rewrite V;auto with arith.
Qed.

Lemma block_index_ok xs p k (N:k<count_occ pair_eq xs p) :
 nth_error xs (block_index xs p k)=Some p /\
 block_rank xs p (block_index xs p k)=k.
Proof.
 revert k N. induction xs as [|q tl IH];intros k N;cbn in N;[lia|].
 cbn [block_index]. destruct (pair_eq q p) as [Q|Q].
 - destruct k as [|k].
   + cbn. now subst.
   + destruct (IH k ltac:(lia)) as [A C]. cbn.
     destruct (pair_eq q p);[now rewrite C|congruence].
 - destruct (IH k N) as [A C]. cbn. destruct (pair_eq q p);[congruence|auto].
Qed.

Definition make_key (a b:pairs) (j:nat) : address :=
 match nth_error b j with
 | Some (v,w)=>if Nat.eq_dec (mult a v w) 0 then inr v
               else inl (block_index a (v,w) (block_rank b (v,w) j))
 | None=>inr 0
 end.

Section Residual.
Context {C G H : graph} {B V : board} {a b:pairs}.
Variable N:residual C G H B V a b.

Lemma retained_name i v w (I:nth_error b i=Some (v,w)) (M:mult a v w<>0) :
 nth_error a (block_index a (v,w) (block_rank b (v,w) i))=Some (v,w) /\
 block_rank a (v,w) (block_index a (v,w) (block_rank b (v,w) i))=block_rank b (v,w) i.
Proof.
 apply block_index_ok.
 pose proof (proj1 (@block_rank_ok b _ _ I)) as R.
 change (block_rank b (v,w) i < mult b v w) in R.
 change (block_rank b (v,w) i < mult a v w).
 destruct (@retain_counts _ _ _ _ _ _ _ N v w ltac:(lia)) as [X _].
 unfold remains in X. destruct (keep B v);lia.
Qed.

Lemma key_info i n (I:i<length b) (T:make_key a b i=inl n) :
 exists p,nth_error b i=Some p /\ nth_error a n=Some p /\ block_rank a p n=block_rank b p i.
Proof.
 unfold make_key in T. destruct (nth_error b i) as [[v w]|] eqn:U;[|discriminate].
 destruct (Nat.eq_dec (mult a v w) 0) as [X|X];[discriminate|].
 inversion T;subst. exists (v,w). split;[reflexivity|exact (retained_name i U X)].
Qed.

Lemma assignment : keys C G B V a b (make_key a b).
Proof.
 constructor.
 - intros j v w Y.
   assert (P:0<mult b v w).
   { apply (proj1 (count_occ_In pair_eq _ _)). exact (nth_error_In b j Y). }
   destruct (@locations _ _ _ (identified N) v w P) as [F F'].
   apply wire_live in F,F'. destruct F as [_ F], F' as [_ F'].
   apply (proj2 (keep_iff B v)) in F. apply (proj2 (keep_iff V w)) in F'.
   unfold make_key. rewrite Y.
   destruct (Nat.eq_dec (mult a v w) 0) as [M|M].
   + destruct (@trace_back _ _ _ _ _ _ _ N v w P) as [Q|[Q ->]];[lia|auto].
   + split;[exact (proj1 (retained_name j Y M))|auto].
 - intros i j n I J T U.
   destruct (key_info I T) as [p [A [P R]]].
   destruct (key_info J U) as [q [D [Q S]]].
   assert (q=p) by congruence. subst q.
   rewrite <- (proj2 (@block_rank_ok b _ _ A)),<- (proj2 (@block_rank_ok b _ _ D)).
   now rewrite <- R,<- S.
 - intros n v w P T.
   destruct (Nat.eq_dec (block_load C G B V v w) 0) as [Z|Z]; [left|right;lia].
   destruct (@block_rank_ok a _ _ P) as [I J].
   change (block_rank a (v,w) n < mult a v w) in I.
   destruct (@retain_counts _ _ _ _ _ _ _ N v w ltac:(lia)) as [Y _].
   unfold remains in Y. rewrite T,Z,Nat.sub_0_r in Y.
   rewrite <- Y in I. destruct (@block_index_ok b (v,w) _ I) as [X R].
   exists (block_index b (v,w) (block_rank a (v,w) n)).
   split;[apply nth_error_Some;congruence|].
   unfold make_key. rewrite X,R,J. destruct (Nat.eq_dec (mult a v w) 0);[lia|reflexivity].
Qed.
End Residual.

Theorem choose_key L R C G H B V a b
 (O:operation L R C G H B V a) (N:residual C G H B V a b) :
 exists key, keys C G B V a b key.
Proof. exists (make_key a b). exact (assignment N). Qed.
