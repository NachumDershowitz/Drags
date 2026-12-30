(* Theorem 65: structural distributivity over an overlapping sum. *)
From Coq Require Import List Arith Lia.
Require Import Wiring Sharing Sums.
Set Implicit Arguments.
Definition local_board A (w:Board) : Board :=
 fun x=> if in_dec Nat.eq_dec x (verts A) then w x else None.
Definition invariant A (w:Board) := forall x y,live A x -> w x=Some y -> live A y.
Lemma origin A w x : live A x -> local_board A w x=w x.
Proof. unfold local_board,live;destruct (in_dec _ _ _);congruence. Qed.
Lemma cut_sub A w : sub (local_board A w) w.
Proof. intros x y;unfold local_board;destruct (in_dec _ _ _);congruence. Qed.
Lemma included_reach a w (S:sub a w) x y : reaches a x y -> reaches w x y.
Proof. induction 1; eauto using hit,hop. Qed.
Lemma cut_chain A G w (P:Sums.part A G) (W:chain_ok G w) (K:invariant A w) :
 chain_ok A (local_board A w).
Proof.
 constructor.
 - intros x y L. unfold local_board in L. destruct (in_dec _ _ _) as [I|N];try discriminate.
   destruct (typed W x L) as [_ [[a E] _]]. split;auto. split;[|eapply K;eauto].
   exists a. change (label A x=inr a). rewrite (proj1 (proj2 (P x I)));auto.
 - intros x R; exact (free W (included_reach (cut_sub A w) R)).
Qed.
Lemma cut_rho A G w (P:Sums.part A G) (W:chain_ok G w) (K:invariant A w) x :
 live A x -> rho A (local_board A w) x=rho G w x.
Proof.
 intro X. symmetry. apply terminal_unique; auto.
 - destruct (resolves A (local_board A w) x) as [H|H].
   + left;auto.
   + right;eapply included_reach;[apply cut_sub|exact H].
 - pose proof (cut_chain P W K) as T.
   rewrite <- (origin A w (rho A (local_board A w) x) (surviving x T X)).
   apply terminal;auto.
Qed.
Lemma le_vsum l f g :
 (forall x, In x l -> f x<=g x) -> vsum l f<=vsum l g.
Proof.
 induction l as [|a l IH];intros H;simpl;auto.
 apply Nat.add_le_mono;[apply H;simpl;auto|apply IH;intros;apply H;simpl;auto].
Qed.
Lemma cut_valid ar A G w (a:Good ar A) (g:Good ar G) (P:Sums.part A G)
 (W:valid G w) (K:invariant A w) : valid A (local_board A w).
Proof.
 pose proof (cut_chain P (proj1 W) K) as J. split;auto. intro r.
 destruct (in_dec Nat.eq_dec r (names A)) as [R|R].
 - assert (V:forall x,pred A x<=pred G x).
   { apply (pred_mono G (wf_from_signature a)). intros x X.
     destruct (P x X) as [Y [_ [T _]]];auto. }
   transitivity (load G w r).
   + rewrite (charge_sum _ _ a), (charge_sum _ _ g).
     eapply Nat.le_trans;[|apply vsum_sub;[exact (unique a)|intros x X;exact (proj1 (P x X))]].
     apply le_vsum. intros x X. destruct (anc A (local_board A w) r x) eqn:L;[|lia].
     apply (anc_iff _ _ J) in L. apply (included_reach (cut_sub A w)) in L.
     rewrite (proj2 (anc_iff r x (proj1 W)) L);apply V.
   + specialize (V r). destruct (P r R) as [_ [_ [_ D]]]. specialize (proj2 W r) as H.
     unfold deg,Sharing.roots in D. lia.
 - rewrite (load_zero r (typed J) R);lia.
Qed.
Lemma cut_part ar A G w (a:Good ar A) (g:Good ar G) (P:Sums.part A G)
 (W:valid G w) (K:invariant A w) :
 Sums.part (wired A (local_board A w)) (wired G w).
Proof.
 intros x X. apply alive in X. destruct X as [X N].
 destruct (P x X) as [Y [L [E D]]]. pose proof N as Lx.
 rewrite (origin A w x X) in N. split;[apply alive;auto|]. split; [exact L|]. split.
 - change (map (rho A (local_board A w)) (args A x)=map (rho G w) (args G x)).
   rewrite <- E. apply map_ext_in. intros y Z.
   apply (cut_rho P (proj1 W) K). exact (closed a x y X Z).
 - pose proof (indegree_preserved x a (cut_valid a g P W K) Lx).
   pose proof (indegree_preserved x g W N).
   unfold deg,Sharing.roots in *. lia.
Qed.

Definition cross D C (w:Board) :=
 (forall x y, w x=Some y -> live D x -> live C y) /\
 (forall x y, w x=Some y -> live C x -> live D y).
Lemma cut_cross D C S (w:Board) (X:cross D C w) (U:union D C S) :
 invariant S w /\ cross D C (local_board S w).
Proof.
 destruct X as [F B],U as [P [Q I]]. split.
 - intros x y L E. apply I. apply I in L. destruct L; [right;eapply F|left;eapply B];eauto.
 - split; intros x y E L;apply cut_sub in E; eauto.
Qed.
Lemma alive_local A w x :
 live (wired A (local_board A w)) x <-> live A x /\ w x=None.
Proof. unfold live,verts. rewrite Wiring.alive. unfold local_board,verts. destruct (in_dec _ _ _);tauto. Qed.
Definition product ar A C S w :=
 Good ar S /\ union A C S /\ cross A C w /\ valid S w.
Section Law.
Context {ar:nat->nat} {D E I C S F:graph} {w:Board}.
Hypotheses (d:Good ar D) (e:Good ar E) (i:Good ar I) (c:Good ar C)
 (f:Good ar F) (U:union D E S) (T:union S C F)
 (M:overlap D E I) (K:cross S C w) (W:valid F w)
 (safe:forall x y,live C x -> w x=Some y -> live I y).
Lemma prepare A (a:Good ar A) (L:Sums.part A S) (R:Sums.part I A) :
 exists Y, product ar A C Y (local_board Y w) /\
 Sums.part (wired Y (local_board Y w)) (wired F w).
Proof.
 destruct (sums_exist f (wf_from_signature a) (wf_from_signature c)
    (part_chain L (proj1 T)) (proj1 (proj2 T))) as [Y [g [P V]]].
 assert (X:cross A C w).
 { split;intros x y E' H.
   - exact (proj1 K x y E' (proj1 (L _ H))).
   - exact (proj1 (R y (safe H E'))). }
 destruct (cut_cross X V) as [B Z]. exists Y. split.
 - unfold product. split;auto. split;auto. split;auto. exact (cut_valid g f P W B).
 - exact (cut_part g f P W B).
Qed.
Theorem theorem65 :
 exists A B J,
   product ar D C A (local_board A w) /\
   product ar E C B (local_board B w) /\
   product ar I C J (local_board J w) /\
   union (wired A (local_board A w)) (wired B (local_board B w)) (wired F w) /\
   overlap (wired A (local_board A w)) (wired B (local_board B w)) (wired J (local_board J w)).
Proof.
 destruct (prepare d (proj1 U) (proj1 M)) as [A [PA LA]].
 destruct (prepare e (proj1 (proj2 U)) (proj1 (proj2 M))) as [B [PB LB]].
 destruct (prepare i (part_chain (proj1 M) (proj1 U)) (self_part I)) as [J [PJ LJ]].
 exists A,B,J. split;[exact PA|]. split;[exact PB|]. split;[exact PJ|].
 destruct PA as [_ [[_ [_ HA]] _]], PB as [_ [[_ [_ HB]] _]], PJ as [_ [[_ [_ HJ]] _]].
 destruct U as [_ [_ HS]],T as [_ [_ HF]], M as [_ [_ HI]].
 assert (O:forall x,live (wired J (local_board J w)) x <->
    live (wired A (local_board A w)) x /\ live (wired B (local_board B w)) x).
 { intro x. rewrite !alive_local,HJ,HA,HB,HI. tauto. }
 split.
 - split;auto. split;auto. intro x. rewrite !alive_local.
   rewrite (output_live F w x), (Sharing.keep_iff w x).
   fold (live F x). rewrite HF,HS,HA,HB;tauto.
 - split;[eapply part_inside;[exact LJ|exact LA|firstorder]|].
   split;[eapply part_inside;[exact LJ|exact LB|firstorder]|exact O].
Qed.
End Law.
