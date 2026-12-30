(* One witness slot per internal name plus a free slot. Slots may share
   a copy identifier. This variant does not require identifying or
   renaming private parameters along a guarded conversion. *)
From Coq Require Import List Arith Bool Lia.
Require Import Sharing ChurchRosser Indexed Interface Frames Draw Layout Tests
  Covers Protocol BoundNames CutPlan Comparisons Allocation MakeTrial MakeCopies
  Reunion Occurrence89 TestUpgradeTotal.
Import ListNotations.
Set Implicit Arguments.

Definition all_deleted (t:trial) := forall a,deleted t a=true.
Definition total_test (op:operation) (rules:Rel named) (D E:named) :=
 singles D /\ face D E /\
 forall t p A, all_deleted t ->
    family D (fun _=>1) t -> NoDup (universe (sample t)) ->
    private D E p -> copies D E t p A -> comparisons op rules D (fun _=>1) t p A.

Definition chosen (e:experiment) (w:nat->nat) :=
 forall i, In i (pos e) -> In (w i) (universe e) /\ hits e (w i) i=true.
Definition slots (e:experiment) (w:nat->nat) (a:nat) :=
 nodup Nat.eq_dec (a::map w (pos e)).
Definition witness_test (op:operation) (rules:Rel named) (D E:named) :=
 singles D /\ face D E /\
 forall t p A, all_deleted t ->
    family D (fun _=>1) t -> NoDup (universe (sample t)) ->
    private D E p -> copies D E t p A ->
    forall w a, chosen (sample t) w -> In a (universe (sample t)) ->
      comparison op rules D t p A (slots (sample t) w a).

Lemma slots_member e w a c :
 In c (slots e w a) <-> c=a \/ exists i, In i (pos e) /\ w i=c.
Proof.
 unfold slots. rewrite nodup_In. cbn [In]. rewrite in_map_iff.
 split;intros [H|[i [U V]]]; [left;congruence|right;now exists i|left;congruence|right;now exists i].
Qed.
Lemma slots_bound e w a : length (slots e w a)<= S (length (pos e)).
Proof.
 pose proof (NoDup_incl_length (NoDup_nodup Nat.eq_dec (a::map w (pos e)))
  (fun x h=>proj1 (nodup_In Nat.eq_dec _ x) h)) as U.
 cbn [length] in U. now rewrite length_map in U.
Qed.
Lemma slots_incl e w a (H:chosen e w) (I:In a (universe e)) :
 incl (slots e w a) (universe e).
Proof.
 intros c C. apply slots_member in C as [->|[i [U <-]]];[auto|exact (proj1 (H _ U))].
Qed.
Lemma slots_cover e w a (H:chosen e w) :
 covers (pos e) (hits e) (slots e w a).
Proof.
 intros i I. exists (w i);split;[apply slots_member;right;now exists i|exact (proj2 (H _ I))].
Qed.

Lemma all_members_needed ps hit l (K:minimal ps hit l) :
 forall c, In c l <-> exists i, In i ps /\ witness hit l i=c.
Proof.
 intro c;split.
 - intro U. destruct (in_dec Nat.eq_dec c (map (witness hit l) ps)) as [J|J].
   + apply in_map_iff in J as [i [M N]]. now exists i.
   + exfalso. apply (proj2 K _ U). intros i I.
     destruct (witness_correct i (proj1 K) I) as [X Y].
     exists (witness hit l i);split;auto. apply in_omit;split;auto.
     intro Z. apply J. rewrite <-Z. now apply in_map.
 - intros [i [I <-]]. exact (proj1 (witness_correct i (proj1 K) I)).
Qed.
Lemma comparison_set op rules D t p A l k :
 (forall c,In c l <-> In c k) ->
 comparison op rules D t p A l -> comparison op rules D t p A k.
Proof.
 intros F H m M.
 assert (Ml:exact_mask D t p l m).
 { intro v. rewrite (M v). split;intros [c [a [I R]]];exists c,a;split;[apply F| |apply F|];auto. }
 destruct (H m Ml) as [X [Y [G [T R]]]]. exists X,Y.
 assert (J:forall b z,In z (CutPlan.side b l) <-> In z (CutPlan.side b k)).
 { intros b z. unfold CutPlan.side. rewrite !in_map_iff. split;intros [c [P Q]];exists c;split;[|apply F| |apply F];auto. }
 assert (L:forall b U,forms A (CutPlan.side b l) U -> forms A (CutPlan.side b k) U).
 { intros b U [G1 [G2 G3]]. split;[intros z Z;apply G1,J;auto|].
   split;intros y R0;[destruct (G2 _ R0) as [z [x [I B]]]|destruct (G3 _ R0) as [z [x [I B]]]];
    exists z,x;split;[apply J| |apply J|];auto. }
 auto.
Qed.
Theorem witness_total op rules D E :
 witness_test op rules D E -> total_test op rules D E.
Proof.
 intros [S [F W]]. split;auto. split;auto. intros t p A T B N P C.
 specialize (W _ _ _ T B N P C).
 unfold comparisons. set (e:=sample t) in *. cbn zeta.
 destruct (pos e) as [|i r] eqn:H.
 - intros c I. pose (w:=fun _:nat=>0).
   assert (K:chosen e w) by (unfold chosen;rewrite H;intros u Q;contradiction).
   eapply comparison_set;[|exact (W w c K I)].
   intro z. rewrite slots_member,H. cbn [In]. split;[intros [Q|[u [U V]]];[left;congruence|contradiction]|intros [Q|Q];[left;congruence|contradiction]].
 - intros l I U R Q Len. rewrite <-H in Q.
   pose (w:=witness (hits e) l).
   assert (K:chosen e w).
   { intros j J. destruct (witness_correct j (proj1 Q) J). split;[apply I|];auto. }
   split.
   + assert (Z:In i (pos e)) by (rewrite H;now left).
     eapply comparison_set;[|exact (W w (w i) K (proj1 (K i Z)))].
     intro c. rewrite slots_member,(all_members_needed Q c). unfold w.
     split;[intros [->|J];[now exists i|auto]|auto].
   + intros c J _. eapply comparison_set;[|exact (W w c K J)].
     intro z. rewrite slots_member. cbn [In]. rewrite (all_members_needed Q z).
     unfold w. split;intros [X|X];auto.
Qed.

Definition restrict_to t s :=
 {| sample:={|universe:=s;pos:=pos (sample t);hits:=hits (sample t);
               eligible:=s;change:=change (sample t)|};
    deleted:=deleted t;reserve:=reserve t;destination:=destination t |}.
Lemma restrict_family D t s :
 singles D -> family D (fun _=>1) t -> incl s (universe (sample t)) ->
 family D (fun _=>1) (restrict_to t s).
Proof.
 intros S F I. constructor.
 - exact (position_set F).
 - exact (distinct_positions F).
 - exact (required_deletion F).
 - intros c C. exact (permitted F c (I c C)).
 - intros c C. pose proof (permitted F c (I c C)) as P.
   unfold allowed in P. unfold regular. cbn [reserve restrict_to].
   destruct (reserve t c) as [[i k]|];auto.
   destruct P as [_ [x [X [_ K]]]]. left. rewrite (S _ X) in K. lia.
 - intros c a i C. exact (@target_live D (fun _=>1) t F c a i (I _ C)).
 - intros c i C. exact (@cover_test D (fun _=>1) t F c i (I _ C)).
 - exact (unit_subfamily I (at_most_one F)).
Qed.

Section Implementation.
Context {op:operation} (laws:local_laws op) {rules:Rel named} (R:variants rules).

Theorem total_witness D E :
 total_test op rules D E -> witness_test op rules D E.
Proof.
 intros [S [F T]]. split;auto. split;auto. intros t p A Del B _ P C w a H K.
 set (l:=slots (sample t) w a).
 pose proof (slots_incl a H K) as I.
 pose proof (@restrict_family D t l S B I) as J.
 assert (N:NoDup l) by apply NoDup_nodup.
 assert (G:copies D E (restrict_to t l) p A) by (intros c U;apply C,I;auto).
 pose proof (T (restrict_to t l) p A Del J N P G) as M.
 intros m L.
 exact (@family_travel op laws rules D E (fun _=>1) (restrict_to t l) p A m R J N
      (incl_refl _) N (slots_cover a H) P G L M).
Qed.

Theorem total_frames D E :
 total_test op rules D E -> safe op rules D E.
Proof.
 intros [S [F T]]. split;[exact F|]. intros U V H.
 destruct (total_normal_form F H) as [f [X [Y [A [B [C [I [J All]]]]]]]].
 apply (enclose I J).
 pose proof (plan_sound B) as L.
 pose (q:=fun _:nat=>1).
 assert (Q:groups D q) by (intros x [_ Hx];unfold q;lia).
 assert (K:forall a, occurs D a -> remove_label f a=false -> exists x,rooted D x /\ label D x=inr a)
   by (intros a _ Ha;rewrite All in Ha;discriminate).
 destruct (@allocate f D q L Q) as [l Alloc].
 destruct (@make_trial f q l D L A K Q Alloc)
     as [t [Spec [Family [Distinct [Sub [Unique Cover]]]]]].
 destruct (fresh_alphabet D E (outer_vars f l)) as [p [d [N [Dec O]]]].
 destruct (@make_copies f q l D E t p F L Q Alloc Spec Family) as [Alg Copies].
 destruct (make_mask D t p (universe (sample t))) as [m M].
 assert (Z:all_deleted t) by (unfold all_deleted;rewrite (deletion Spec);auto).
 pose proof (T t p Alg Z Family Distinct N Copies) as Test.
 destruct (@family_travel op laws rules D E q t p Alg m R Family Distinct Sub Unique Cover N Copies M Test)
     as [P [W [G [Y0 Path]]]].
 exact (@reunite op laws rules f q l D E X Y t p m d Alg P W R F B C Alloc Spec N Dec O M Copies G Y0 Path).
Qed.

Theorem witness_frames D E :
 witness_test op rules D E -> safe op rules D E.
Proof. intro W. exact (total_frames (witness_total W)). Qed.

Theorem original_witness D E :
 occurrence_test op rules D E -> witness_test op rules D E.
Proof.
 intros [S [F T]]. apply total_witness. split;auto.
Qed.
End Implementation.

Lemma internal_positions D q t : all_deleted t -> family D q t ->
 forall n, In n (pos (sample t)) <-> exists x b, rooted D x /\ name D x=n /\ label D x=inl b.
Proof.
 intros H F n. rewrite (position_set F). split.
 - intros [x [X [N U]]]. destruct (label D x) as [b|a] eqn:E.
   + now exists x,b.
   + rewrite H in U;discriminate.
 - intros [x [b [X [N E]]]]. exists x;split;auto. split;auto. now rewrite E.
Qed.
