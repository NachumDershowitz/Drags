(* Construct the comparison family from a frame and an allocation.
   Compute the truth tables on the finite supports of vertices,
   registers, and edge targets; no decidability on plans is assumed. *)
From Coq Require Import List Arith Lia Bool.
Require Import Sharing Covers ChurchRosser Indexed RootMaps Interface Frames
 Draw Tests Layout CutPlan CutSupport.
Import ListNotations.
Set Implicit Arguments.

Local Definition positive_list D :=
 flat_map (fun x=>match label D x with inl _=>[]|inr a=>[a] end) (Wiring.heads D).
Local Lemma positive_list_ok D a : In a (positive_list D) <-> positive D a.
Proof.
  unfold positive_list,positive,incoming. rewrite in_flat_map.
  split; intros [x [X L]]; exists x; split;[assumption| |assumption|].
  - destruct (label D x);[contradiction|]. destruct L as [->|[]]. easy.
  - rewrite L. now left.
Qed.

Local Definition pair_dec (x y:nat*nat) : {x=y}+{x<>y}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Local Definition regular_check (D:named) (q:nat->nat) (r:option (nat*nat)) :=
 match r with
 | None=>true
 | Some (i,k)=> Nat.eqb k (q i) ||
     (if in_dec pair_dec (i,k)
        (map (fun x=>(name D x,roots D x)) (RootMaps.support D))
      then true else false)
 end.
Local Lemma regular_check_ok D q t c :
 regular_check D q (reserve t c)=true <-> regular D q t c.
Proof.
  unfold regular. destruct (reserve t c) as [[i k]|];[|easy].
  cbn [regular_check]. rewrite orb_true_iff, Nat.eqb_eq.
  destruct (in_dec _ _ _) as [A|A].
  - apply in_map_iff in A. destruct A as [x [H X]]. injection H as N R.
    apply support_ok in X. split;[intro;right;exists x;auto|auto].
  - split;[intros [E|E];[auto|discriminate]|].
    intros [E|[x [X [N R]]]];[auto|]. exfalso. apply A.
    apply in_map_iff. exists x. split;[now rewrite N,R|now apply support_ok].
Qed.
Local Definition touch_check D (mask:nat->bool) (r:option (nat*nat)) (d:nat->option nat) i :=
 (match r with Some (j,_)=>Nat.eqb j i|None=>false end) ||
 existsb (fun a=>mask a && match d a with Some j=>Nat.eqb j i|None=>false end)
         (positive_list D).
Local Lemma touch_check_ok D t c i :
 touch_check D (deleted t) (reserve t c) (destination t c) i=true <-> touched D t c i.
Proof.
  unfold touch_check,touched. rewrite orb_true_iff,existsb_exists. split.
  - intros [R|[a [P T]]].
    + left. destruct (reserve t c) as [[j k]|]; [|discriminate]. apply Nat.eqb_eq in R.
      now exists k;subst j.
    + right. exists a. apply positive_list_ok in P. apply andb_true_iff in T as [A H].
      destruct (destination t c a) as [j|];[|discriminate].
      apply Nat.eqb_eq in H. subst j. auto.
  - intros [[k R]|[a [A [P T]]]].
    + left. now rewrite R,Nat.eqb_refl.
    + right. exists a. split;[now apply positive_list_ok|]. now rewrite A,T,Nat.eqb_refl.
Qed.

Local Definition residual_entries f (L:list nat) :=
 flat_map (fun n=>match register f n with Some (inl _,_)=>[res n]|_=>[] end) L.
Local Definition catalogue f l L := nodup Nat.eq_dec
  (map base (seq 0 (count f)) ++ residual_entries f L ++ map grp (batches l)).
Local Lemma catalogue_spec f l L (R:forall n a k,register f n=Some (a,k) -> In n L) c :
 In c (catalogue f l L) <-> member f l c.
Proof.
  unfold catalogue,residual_entries. rewrite nodup_In, !in_app_iff, !in_map_iff, in_flat_map.
  split.
  - intros [[j [<- J]]|[[n [N X]]|[u [<- U]]]].
    + constructor. apply in_seq in J. lia.
    + destruct (register f n) as [[[i|z] k]|] eqn:A; try contradiction.
      destruct X as [<-|[]]. eapply mres. exact A.
    + now apply mgrp.
  - destruct 1.
    + left. exists j. split;[easy|apply in_seq;lia].
    + right. left. exists n. split;[eapply R; eassumption|]. rewrite H. now left.
    + right. right. now exists c.
Qed.


Local Definition positions f (D:named) := map (name D)
  (filter (fun x=>retained f (label D x)) (RootMaps.support D)).
Local Definition tables f q l D L : trial :=
 {| sample :=
    {| universe:=catalogue f l L;
       pos:=positions f D;
       hits:=fun c=>touch_check D (remove_label f) (rsv f q l c) (dest f l c);
       eligible:=filter (fun c=>regular_check D q (rsv f q l c)) (catalogue f l L);
       change:=eq |};
    deleted:=remove_label f;
    reserve:=rsv f q l;
    destination:=dest f l |}.
Local Lemma keep_iff f (a:nat+nat) :
 retained f a=true <-> match a with inl _=>True|inr v=>remove_label f v=false end.
Proof. destruct a;[easy|apply negb_true_iff]. Qed.
Local Lemma positions_ok f D i :
 In i (positions f D) <-> valid_address f D 0 (inl i).
Proof.
  unfold positions. rewrite in_map_iff. split.
  - intros [x [N R]]. apply filter_In in R as [U K]. apply support_ok in U. now exists x.
  - intros [x [U [N K]]]. exists x. split;[easy|]. apply filter_In. now rewrite support_ok.
Qed.
Local Lemma positions_once f D : NoDup (positions f D).
Proof.
  unfold positions. apply nd_image.
  - apply NoDup_filter,NoDup_filter,(once (well D)).
  - intros x y X Y N. apply filter_In in X as [U _]. apply filter_In in Y as [V _].
    rewrite support_ok in U,V. eapply distinct; eassumption.
Qed.

Section Family.
Context {f:plan} {q:nat->nat} {l:layout} {D:named}.
Hypotheses (S:sound_plan f D)
 (R:forall a, occurs D a -> remove_label f a=false -> exists x, rooted D x /\ label D x=inr a)
 (Q:groups D q) (A:allocation f q l).

Local Lemma reservation c i k :
 member f l c -> rsv f q l c=Some (i,k) ->
 In i (positions f D) /\ (exists x, rooted D x /\ name D x=i /\ 1<=k<=roots D x) /\
 (k=q i \/ exists n, c=res n /\ register f n=Some (inl i,k)).
Proof.
  destruct 1 as [j J|n v r H|u B].
  - rewrite save_base. discriminate.
  - rewrite (save_res f q l n H). intro E. injection E as <- <-.
    destruct (plan_root S _ H) as [V P].
    destruct (plan_limit S _ H) as [x [X [N K]]].
    split;[now apply positions_ok|]. split;[exists x;auto|]. right. now exists n.
  - rewrite save_grp. intro E. injection E as <- <-.
    destruct (batch_edge A u B) as [J [z [Z H]]].
    pose proof (@plan_edge f D S _ _ _ J Z H) as V.
    split;[apply positions_ok;exact V|]. split;[|auto].
    destruct V as [x [X [N K]]]. exists x. split;[easy|]. split;[easy|].
    rewrite <-N. apply Q. exact X.
Qed.
Local Lemma reserved_once c d i k j :
 member f l c -> member f l d -> q i=1 ->
 rsv f q l c=Some (i,k) -> rsv f q l d=Some (i,j) -> 1<k -> 1<j -> c=d.
Proof.
  intros C D' U B H K J.
  destruct (proj2 (proj2 (reservation C B))) as [E|[n [-> N]]]; [lia|].
  destruct (proj2 (proj2 (reservation D' H))) as [E|[m [-> M]]]; [lia|].
  f_equal. eapply plan_inj; eassumption.
Qed.

Local Lemma position_target c a i :
 member f l c -> remove_label f a=true -> positive D a ->
 dest f l c a=Some i -> In i (positions f D).
Proof.
  intros C H P B. pose proof (@plan_used _ _ S _ _ (idx_ok A C) P H) as V.
  unfold dest in B. destruct (redirect f (idx l c) a);[|discriminate].
  injection B as ->. apply positions_ok. exact V.
Qed.

Variable L:list nat.
Hypothesis L_ok:forall n a k,register f n=Some (a,k) -> In n L.
Let t:=tables f q l D L.
Local Lemma built_spec : specifies f q l t.
Proof. constructor;[apply catalogue_spec; exact L_ok|easy|easy|easy]. Qed.
Local Lemma eligible_spec c :
 In c (eligible (sample t)) <-> In c (universe (sample t)) /\ regular D q t c.
Proof.
  rewrite <- regular_check_ok. apply filter_In.
Qed.
Local Lemma built_family : family D q t.
Proof.
  constructor.
  - intro i. change (In i (positions f D) <-> survives D t i).
    rewrite positions_ok. unfold survives. split;intros [x [X [N K]]];
      exists x;split;[assumption| |assumption|];split;try assumption.
    + exact (proj1 (keep_iff f _) K).
    + exact (proj2 (keep_iff f _) K).
  - apply positions_once.
  - exact R.
  - intros c C. apply (members built_spec) in C. unfold allowed.
    cbn [t tables reserve sample pos]. destruct (rsv f q l c) as [[i k]|] eqn:E;[|easy].
    destruct (reservation C E) as [P [U _]]. now split.
  - intros c C. now apply eligible_spec in C as [_ B].
  - intros c a i C. apply (members built_spec) in C. exact (@position_target c a i C).
  - intros c i _ _. exact (touch_check_ok D t c i).
  - intros i c d k j C H. apply (members built_spec) in C,H. exact (@reserved_once c d i k j C H).
Qed.
Local Lemma group_for_port j i xs ys :
 Forall2 (connects l j) xs ys -> In (inl i) xs ->
 exists u, In u (batches l) /\ hole l u=i.
Proof.
  induction 1;[contradiction|]. intros [E|I];[|now apply IHForall2].
  subst x. destruct y as [u|v];[exists u;destruct H as [B [_ T]];auto|contradiction].
Qed.
Local Lemma built_cover (K:supported f D) :
 covers (pos (sample t)) (hits (sample t)) (eligible (sample t)).
Proof.
  apply (@eligible_cover D f q t built_family K).
  - intros x X. apply keep_iff.
  - auto.
  - intros c C G. apply eligible_spec;auto.
  - intros n i k H. exists (res n). split.
    + apply (members built_spec). eapply mres;eassumption.
    + exact (save_res f q l n H).
  - intros j z i J Z I. destruct (main_ok A _ J Z) as [Y [M O]].
    pose proof (ports_ok A _ Y) as U. rewrite M,O in U.
    destruct (group_for_port i U I) as [u [B <-]].
    exists (grp u). split;[apply (members built_spec); now apply mgrp|apply save_grp].
  - intros j J. exists (base j). split;[apply (members built_spec);now apply mbase|].
    split;[apply save_base|]. intros a i _ _ H.
    change (dest f l (base j) a=Some i). unfold dest. now rewrite on_base,H.
Qed.
End Family.

Theorem make_trial f q l D : sound_plan f D -> supported f D ->
 (forall a, occurs D a -> remove_label f a=false -> exists x, rooted D x /\ label D x=inr a) ->
 groups D q -> allocation f q l ->
 exists t, specifies f q l t /\ family D q t /\
 NoDup (universe (sample t)) /\ incl (eligible (sample t)) (universe (sample t)) /\
 NoDup (eligible (sample t)) /\ covers (pos (sample t)) (hits (sample t)) (eligible (sample t)).
Proof.
  intros S K R Q A. destruct (finite_reg S) as [L H]. exists (tables f q l D L).
  split;[apply built_spec;exact H|].
  split;[apply built_family;assumption|].
  assert (N:NoDup (catalogue f l L)) by (apply NoDup_nodup).
  split;[exact N|]. split;[apply incl_filter|].
  split;[now apply NoDup_filter|]. apply built_cover;assumption.
Qed.

Local Lemma slice_root t D p c n a k : register (slice D t p c) n=Some (a,k) ->
 n=c /\ exists i,a=inl i /\ reserve t c=Some (i,k).
Proof.
  cbn [slice register]. destruct (Nat.eq_dec n c) as [E|E];[|discriminate].
  destruct (reserve t c) as [[i j]|]; [|discriminate].
  intro H. inversion H;subst. split;[easy|now exists i].
Qed.
Local Lemma slice_position D q t p c i (F:family D q t) :
 In i (pos (sample t)) -> valid_address (slice D t p c) D 0 (inl i).
Proof.
  rewrite (position_set F i). intros [x [X [N K]]]. exists x. split;[exact X|].
  split;[exact N|]. apply keep_iff. exact K.
Qed.
Local Lemma slice_save D q t c i k (F:family D q t)
 (C:In c (universe (sample t))) (B:reserve t c=Some (i,k)) :
 In i (pos (sample t)) /\ exists x,rooted D x /\ name D x=i /\ 1<=k<=roots D x.
Proof.
  pose proof (permitted F c C) as H. unfold allowed in H. now rewrite B in H.
Qed.
Theorem slice_sound f q l D t p c :
 sound_plan f D -> groups D q -> allocation f q l -> specifies f q l t ->
 family D q t -> In c (universe (sample t)) -> sound_plan (slice D t p c) D.
Proof.
  intros _ _ _ _ F C. constructor.
  - exists (fun _ =>filter
     (fun a=> deleted t a && match destination t c a with None=>true|Some _=>false end)
     (positive_list D)).
    intros i a _. rewrite filter_In, positive_list_ok, andb_true_iff.
    cbn [slice outside]. unfold active. destruct (destination t c a);intuition discriminate.
  - exists [c]. intros n a k B. destruct (slice_root t D p c n B) as [-> _]. now left.
  - intros j a _ P H. cbn [redirect slice]. destruct (destination t c a) as [i|] eqn:B.
    + exact (slice_position p c i F (@target_live D q t F c a i C H P B)).
    + change (active D t c a). unfold active. auto.
  - intros j z a _ _ B. contradiction.
  - easy.
  - intros n a k R. destruct (slice_root t D p c n R) as [_ [i [-> B]]].
    destruct (slice_save c F C B) as [I [x [_ [_ [K _]]]]]. split;[exact (slice_position p c i F I)|auto].
  - intros n m a k j R B. rewrite (proj1 (slice_root t D p c n R)).
    symmetry. exact (proj1 (slice_root t D p c m B)).
  - intros n i k R. destruct (slice_root t D p c n R) as [_ [j [E B]]].
    injection E as ->. destruct (slice_save c F C B) as [_ [x [X [N K]]]].
    exists x. split;[exact X|]. split;[exact N|apply K].
Qed.
