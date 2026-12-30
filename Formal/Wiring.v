(* Drag Rewriting, structural wiring.  Vertices, variables and function
   symbols are natural-number identifiers. Equality of drags is compared
   on their finite carriers, without functional extensionality. *)
From Coq Require Import List Arith Lia Bool.
Import ListNotations.
Set Implicit Arguments.

Record Drag := mkDrag {
  names : list nat;
  lbl : nat -> nat + nat;
  exits : nat -> list nat;
  roots : nat -> nat
}.
Definition sprout d x := exists v, lbl d x = inr v.
Definition internal d x := exists f, lbl d x = inl f.
Definition degree (arity:nat->nat) (l:nat+nat) :=
  match l with inl f => arity f | inr _ => 0 end.
Record Good (arity:nat->nat) (d:Drag) : Prop := {
  unique : NoDup (names d);
  shape : forall x, In x (names d) ->
      length (exits d x) = degree arity (lbl d x);
  closed : forall x y, In x (names d) -> In y (exits d x) -> In y (names d)
}.
Definition Board := nat -> option nat.
Definition sub (a w:Board) := forall x y, a x = Some y -> w x = Some y.
Definition dead (w:Board) x := exists y, w x = Some y.
Definition keep (w:Board) x := match w x with None => true | _ => false end.
Lemma kept w x : keep w x = true <-> w x = None.
Proof. unfold keep. destruct (w x); intuition discriminate. Qed.
Inductive reaches (w:Board) : nat -> nat -> Prop :=
  | hit x y : w x = Some y -> reaches w x y
  | hop x y z : w x = Some y -> reaches w y z -> reaches w x z.
Definition ge w x y := x=y \/ reaches w x y.
Definition acyclic w := forall x, ~ reaches w x x.
Definition legal d (w:Board) :=
  forall x y, w x = Some y -> In x (names d) /\ sprout d x /\ In y (names d).
Record chain_ok (d:Drag) (w:Board) : Prop :=
  { typed : legal d w; free : acyclic w }.
Fixpoint trace (n:nat) (w:Board) x : list nat :=
 match n with
 | 0 => []
 | S k => match w x with Some y => y :: trace k w y | None => [] end
 end.
Fixpoint follow (n:nat) (w:Board) x : nat :=
 match n with
 | 0 => x
 | S k => match w x with Some y => follow k w y | None => x end
 end.
Definition limit d := S (length (names d)).
Definition rho d w x := follow (limit d) w x.
Definition heads d := flat_map (exits d) (names d).
Definition pred d x := count_occ Nat.eq_dec (heads d) x.
Definition anc d w r x := if in_dec Nat.eq_dec r (trace (limit d) w x) then true else false.
Definition load d w r := length (filter (anc d w r) (heads d)).
Definition capacity d w := forall r, load d w r <= roots d r.
Definition valid d w := chain_ok d w /\ capacity d w.
Definition wired d w := mkDrag (filter (keep w) (names d)) (lbl d)
  (fun x => map (rho d w) (exits d x)) (fun r => roots d r - load d w r).

Lemma split_reach w x z : reaches w x z -> exists y, w x = Some y /\ ge w y z.
Proof. inversion 1; subst; unfold ge; eauto. Qed.
Lemma step_ge w x y z : w x = Some y -> ge w y z -> reaches w x z.
Proof. intros H [->|R]; [apply hit|eapply hop]; eauto. Qed.
Lemma trans w x y z : reaches w x y -> reaches w y z -> reaches w x z.
Proof. intros R T. induction R; eauto using hop. Qed.
Lemma via w x y z : ge w x y -> reaches w y z -> reaches w x z.
Proof. intros [->|H]; eauto using trans. Qed.
Lemma ge_trans w x y z : ge w x y -> ge w y z -> ge w x z.
Proof. intros [->|H] [->|K]; unfold ge; eauto using trans. Qed.
Theorem wire_partial_order w : acyclic w ->
 (forall x, ge w x x) /\
 (forall x y z, ge w x y -> ge w y z -> ge w x z) /\
 (forall x y, ge w x y -> ge w y x -> x=y).
Proof.
 intros F; split; [intro; left; reflexivity|]. split; [eauto using ge_trans|].
 intros x y [E|H] [E'|T]; auto. exfalso; apply (F x); eauto using trans.
Qed.
Lemma lift_reach a w x y : sub a w -> reaches a x y -> reaches w x y.
Proof. intros S H. induction H; eauto using hit, hop. Qed.
Lemma sub_ok d a w : chain_ok d w -> sub a w -> chain_ok d a.
Proof.
 intros [T F] H; split.
 - intros x y E. apply T. now apply H.
 - intros x P. apply (F x). eapply lift_reach; eauto.
Qed.
Lemma ge_stop w x y : w x = None -> ge w x y -> x = y.
Proof.
 intros N [E|R]; auto. destruct (split_reach R) as [t [H _]]. congruence.
Qed.
Lemma terminals w x y z :
 ge w x y -> ge w x z -> w y=None -> w z=None -> y=z.
Proof.
 intros [->|R] H Ny Nz; [eauto using ge_stop|].
 revert z H Ny Nz. induction R; intros u G Ny Nu;
 destruct G as [E|T]; [subst; congruence| |subst; congruence|];
 destruct (split_reach T) as [v [K B]];
 assert (v=y) by congruence; subst.
 - eauto using ge_stop.
 - eauto.
Qed.

(* Trace lists successive targets. In an acyclic board it never
   contains the start. One step more than the carrier size suffices. *)
Lemma trace_sound n w x z : In z (trace n w x) -> reaches w x z.
Proof.
 revert x. induction n; intros x; simpl; [tauto|].
 destruct (w x) as [y|] eqn:E; simpl; [|tauto].
 intros [<-|H]; eauto using hit,hop.
Qed.
Lemma trace_nodup n w x : acyclic w -> NoDup (trace n w x).
Proof.
 intros F. revert x. induction n; intros x; simpl; [constructor|].
 destruct (w x) as [y|]; [|constructor]. constructor; auto.
 intros H. apply (F y). eapply trace_sound; eauto.
Qed.
Lemma trace_incl n d w x : legal d w -> incl (trace n w x) (names d).
Proof.
 intro T. revert x; induction n; intro x; simpl; [apply incl_nil_l|].
 destruct (w x) as [y|] eqn:H; [|apply incl_nil_l].
 apply incl_cons; auto. now destruct (T _ _ H) as [_ [_ A]].
Qed.
Lemma trace_short d w x : chain_ok d w ->
 length (trace (limit d) w x) < limit d.
Proof.
 intros [T F]. apply Nat.lt_succ_r. eapply NoDup_incl_length.
 apply trace_nodup; auto. apply trace_incl; auto.
Qed.
Lemma trace_complete n w x z : length (trace n w x) < n ->
 reaches w x z -> In z (trace n w x).
Proof.
 revert x. induction n; intros x S R; [lia|].
 destruct (split_reach R) as [y [E H]]. simpl in *; rewrite E in *.
 simpl in *. destruct H; [auto|right; apply IHn; auto; lia].
Qed.
Lemma trace_end n w x : length (trace n w x) < n -> w (follow n w x)=None.
Proof.
 revert x; induction n; intros x L; [lia|].
 simpl in *. destruct (w x) as [y|] eqn:E; auto. apply IHn; simpl in *; lia.
Qed.
Lemma terminal d w x : chain_ok d w -> w (rho d w x)=None.
Proof. intros C. apply trace_end, trace_short, C. Qed.
Lemma resolves d w x : ge w x (rho d w x).
Proof.
 unfold rho. generalize (limit d); intros n; revert x.
 induction n; intros x; simpl; [now left|].
 destruct (w x) as [y|] eqn:E; [right; eapply step_ge; eauto|now left].
Qed.
Lemma unchanged d w x : w x = None -> rho d w x = x.
Proof. intros H. symmetry. apply (ge_stop H (resolves d w x)). Qed.
Lemma terminal_unique d w x r : chain_ok d w -> ge w x r -> w r = None -> rho d w x = r.
Proof. intros C H N. eapply terminals; [apply resolves|apply H|apply terminal;auto|auto]. Qed.
Lemma surviving d w x : chain_ok d w -> In x (names d) -> In (rho d w x) (names d).
Proof.
 intros [T F] X. destruct (resolves d w x) as [E|R]; [rewrite <- E; auto|].
 clear X. generalize dependent (rho d w x). intros r P. induction P; [now destruct (T _ _ H) as [_ [_ ?]]|auto].
Qed.
Lemma alive d w x : In x (names (wired d w)) <-> In x (names d) /\ w x = None.
Proof. unfold wired; simpl. rewrite filter_In, kept; reflexivity. Qed.
Lemma rho_in d w x : chain_ok d w -> In x (names d) -> In (rho d w x) (names (wired d w)).
Proof. intros C X. apply alive; split; [apply surviving|apply terminal]; auto. Qed.
Lemma rho_step d w x y : chain_ok d w -> w x = Some y -> rho d w x = rho d w y.
Proof.
 intros C E. apply terminal_unique; auto. right. eapply step_ge; [exact E|apply resolves].
 apply terminal; auto.
Qed.

Lemma anc_iff d w r x : chain_ok d w -> (anc d w r x=true <-> reaches w x r).
Proof.
 intros C. unfold anc. destruct in_dec; split; auto; try discriminate.
 - eauto using trace_sound.
 - intros R. exfalso; apply n. apply trace_complete; [apply trace_short|]; auto.
Qed.
Lemma survivor_iff d w r x : chain_ok d w -> w r=None ->
  (reaches w x r <-> rho d w x=r /\ dead w x).
Proof.
 intros C N. split.
 - intro T. split.
   + apply terminal_unique; [auto|right;auto|auto].
   + now destruct (split_reach T) as [a [E _]]; exists a.
 - intros [<- [a E]]. destruct (resolves d w x) as [F|]; auto. congruence.
Qed.
Lemma rho_iff d w x : chain_ok d w -> (w x=None <-> rho d w x=x).
Proof.
 intros C. split. apply unchanged. intros T. specialize (terminal x C). congruence.
Qed.
Lemma empty_exits a d w x y : Good a d -> legal d w ->
  w x=Some y -> exits d x=[].
Proof.
 intros G T E. destruct (T _ _ E) as [X [[v V] _]].
 apply length_zero_iff_nil. rewrite (shape G _ X), V. reflexivity.
Qed.
Lemma well_formed a d w : Good a d -> chain_ok d w -> Good a (wired d w).
Proof.
 intros G C. constructor.
 - apply NoDup_filter. apply G.
 - intros x X. apply alive in X. destruct X as [X N]. simpl.
   rewrite length_map. apply shape; auto.
 - intros x y X Y. apply alive in X. simpl in Y.
   apply in_map_iff in Y. destruct Y as [z [<- Y]].
   apply rho_in; auto. eapply closed; [exact G|apply X|exact Y].
Qed.
Lemma internal_stays d w x : legal d w -> internal d x -> w x=None.
Proof.
 intros T [f F]. destruct (w x) as [v|] eqn:E; auto.
 destruct (T _ _ E) as [_ [[t U] _]]. congruence.
Qed.
Theorem indexed_exits d w x : chain_ok d w -> internal d x ->
 (In x (names d) <-> In x (names (wired d w))) /\
 (forall i, nth_error (exits (wired d w) x) i =
            option_map (rho d w) (nth_error (exits d x) i)).
Proof.
 intros [T F] X. split. rewrite alive; intuition eauto using internal_stays.
 intro. apply nth_error_map.
Qed.
Lemma heads_map a d w : Good a d -> legal d w ->
 heads (wired d w) = map (rho d w) (heads d).
Proof.
 intros G T. unfold heads, wired. simpl. generalize (names d) as l.
 intros l; induction l as [|x l IH]; simpl; auto.
 unfold keep at 1. destruct (w x) as [v|] eqn:E.
 - rewrite (empty_exits x G T E). auto.
 - simpl. rewrite map_app. f_equal. assumption.
Qed.
Lemma partition_count (L:list nat) (p q r:nat->bool) :
 (forall x, p x=true <-> q x=true \/ r x=true) ->
 (forall x, q x=true -> r x=true -> False) ->
 length (filter p L) = length (filter q L)+length (filter r L).
Proof.
 intros H K; induction L as [|x l I]; simpl; auto.
 specialize (H x); specialize (K x).
 destruct (p x), (q x), (r x); simpl in *; intuition (try discriminate; try lia).
Qed.
Lemma count_filter (l:list nat) f r :
 count_occ Nat.eq_dec (map f l) r = length (filter (fun x=>Nat.eqb (f x) r) l).
Proof.
 induction l as [|x l I]; simpl; auto.
 destruct (Nat.eq_dec (f x) r) as [E|N].
 - rewrite E,Nat.eqb_refl; simpl; auto.
 - apply Nat.eqb_neq in N. rewrite N. auto.
Qed.
Lemma count_direct (l:list nat) r :
 count_occ Nat.eq_dec l r = length (filter (fun x=>Nat.eqb x r) l).
Proof. rewrite <- (map_id l) at 1. apply count_filter. Qed.
Theorem predecessor_formula a d w r :
 Good a d -> chain_ok d w -> w r=None ->
 pred (wired d w) r = pred d r + load d w r.
Proof.
 intros G C N. unfold pred,load. rewrite (heads_map G (typed C)).
 rewrite count_filter, count_direct. apply partition_count; intro x.
 - rewrite !Nat.eqb_eq, (anc_iff r x C). split.
   + intro E. rewrite <- E. apply resolves.
   + intros H. apply terminal_unique; auto.
 - rewrite Nat.eqb_eq, (anc_iff r x C). intros ->. apply (free C).
Qed.
Theorem indegree_preserved a d w r :
 Good a d -> valid d w -> w r=None ->
 pred (wired d w) r + roots (wired d w) r = pred d r + roots d r.
Proof.
 intros G [C K] N. rewrite (predecessor_formula r G C N).
 simpl. 
 specialize (K r); lia.
Qed.

(* From edge-occurrence counting to the sum over predecessor counts. *)
Fixpoint vsum (l:list nat) (f:nat->nat) :=
 match l with []=>0 | x::xs=>f x+vsum xs f end.
Lemma vsum_ext l f g : (forall x, In x l -> f x = g x) -> vsum l f = vsum l g.
Proof.
 induction l as [|a l I]; intros H; simpl; auto. rewrite (H a (or_introl eq_refl)).
 f_equal. apply I. intros; apply H; simpl; auto.
Qed.
Lemma vsum_zero l : vsum l (fun _=>0)=0.
Proof. induction l; simpl; auto. Qed.
Lemma vsum_one l x f : NoDup l -> In x l ->
 vsum l (fun y=>if Nat.eq_dec x y then S (f y) else f y) = S (vsum l f).
Proof.
 intro U; induction U as [|y l N U I]; simpl; [tauto|].
 intros [E|H].
 - subst. destruct (Nat.eq_dec x x); [|congruence]. simpl. f_equal. f_equal.
   apply vsum_ext. intros z Z. destruct (Nat.eq_dec x z); auto; congruence.
 - destruct (Nat.eq_dec x y); [congruence|]. rewrite (I H). lia.
Qed.
Lemma occurrence_sum l v : NoDup v -> incl l v ->
 vsum v (fun x=>count_occ Nat.eq_dec l x) = length l.
Proof.
 intro U; induction l as [|y l I]; intros H; simpl; [apply vsum_zero|].
 rewrite (vsum_one y (fun x=>count_occ Nat.eq_dec l x) U); [rewrite I|]; auto.
 - intros x X; apply H; simpl; auto.
 - apply H; simpl; auto.
Qed.
Lemma filter_occ l (p:nat->bool) x :
 count_occ Nat.eq_dec (filter p l) x =
 if p x then count_occ Nat.eq_dec l x else 0.
Proof.
 induction l as [|y l I]; simpl; [now destruct (p x)|].
 destruct (Nat.eq_dec y x) as [->|N].
 - destruct (p x); simpl; rewrite I; destruct (Nat.eq_dec x x); congruence.
 - destruct (p y); simpl; try assumption. destruct (Nat.eq_dec y x); congruence.
Qed.
Theorem charge_sum a d w r : Good a d ->
 load d w r = vsum (names d) (fun x=>if anc d w r x then pred d x else 0).
Proof.
 intro G. unfold load. symmetry.
 transitivity (vsum (names d) (fun x=> count_occ Nat.eq_dec (filter (anc d w r) (heads d)) x)).
 - apply vsum_ext; intros. symmetry. apply filter_occ.
 - apply occurrence_sum; [apply G|]. intros y Y. apply filter_In in Y.
   destruct Y as [Y _]. apply in_flat_map in Y. destruct Y as [x [X Y]].
   eapply closed; eauto.
Qed.
Definition Q d (w:Board) r :=
 vsum (names d) (fun x => if (negb (keep w x) && Nat.eqb (rho d w x) r)%bool
                          then pred d x else 0).
Lemma equal_booleans b c : (b=true <-> c=true) -> b=c.
Proof. destruct b,c; intuition discriminate. Qed.
Theorem charge_survivor a d w r : Good a d -> chain_ok d w -> w r=None ->
 load d w r = Q d w r.
Proof.
 intros G C N. rewrite (charge_sum w r G). apply vsum_ext. intros x _.
 assert (anc d w r x = (negb (keep w x) && Nat.eqb (rho d w x) r)%bool).
 { apply equal_booleans. rewrite (anc_iff r x C), (survivor_iff r x C N),
     andb_true_iff, Nat.eqb_eq. unfold dead, keep.
   destruct (w x) as [t|]; simpl; split; intros [H1 H2]; split; try congruence; try (exists t; reflexivity); try (destruct H2; congruence). }
 rewrite H. reflexivity.
Qed.
Theorem final_counts a d w r : Good a d -> valid d w -> w r=None ->
 pred (wired d w) r = pred d r + Q d w r /\
 roots (wired d w) r = roots d r - Q d w r.
Proof.
 intros G [C _] N. rewrite <- (charge_survivor r G C N). split.
 - apply (predecessor_formula r G C N).
 - reflexivity.
Qed.

(* Contract any subset.  The relational form allows reuse for the converse
   staging theorem without equality of functions. *)
Definition transport d (a w:Board) : Board :=
 fun x=>match a x with Some _=> None | None=>option_map (rho d a) (w x) end.
Definition contracts d (a b w:Board) :=
 sub a w /\ forall x, b x=transport d a w x.
Lemma transport_contracts d a w : sub a w -> contracts d a (transport d a w) w.
Proof. intro H. split; auto. Qed.
Section Contract.
Variables (d:Drag) (a b w:Board).
Hypothesis W : chain_ok d w.
Hypothesis AB : contracts d a b w.
Lemma first_ok : chain_ok d a.
Proof. exact (sub_ok W (proj1 AB)). Qed.
Lemma residual_wire x y : b x=Some y ->
 a x=None /\ exists t, w x=Some t /\ y=rho d a t.
Proof.
 rewrite (proj2 AB x). unfold transport. destruct (a x); [discriminate|].
 destruct (w x); simpl; intro E; inversion E; eauto.
Qed.
Lemma expand x y : b x=Some y -> reaches w x y.
Proof.
 intros H. destruct (residual_wire H) as [N [t [E ->]]].
 eapply step_ge; [exact E|]. destruct (resolves d a t); [now left|].
 right. eapply lift_reach; [apply AB|auto].
Qed.
Lemma expand_chain x z : reaches b x z -> reaches w x z.
Proof. intro H; induction H; eauto using expand,trans. Qed.
Lemma residual_ok : chain_ok (wired d a) b.
Proof.
 split.
 - intros x y E. destruct (residual_wire E) as [N [t [T ->]]].
   destruct (typed W x T) as [X [L Y]]. rewrite alive. repeat split; auto.
   apply rho_in; auto using first_ok.
 - intros x H. exact (free W (expand_chain H)).
Qed.
Lemma surviving_b x : w x = None <-> a x = None /\ b x = None.
Proof.
 rewrite (proj2 AB x). unfold transport. destruct (a x) as [v|] eqn:E.
 - rewrite (proj1 AB x v E). intuition discriminate.
 - destruct (w x); simpl; intuition discriminate.
Qed.
Lemma residual_path x r : a r=None -> reaches w x r ->
 reaches a x r \/ reaches b (rho d a x) r.
Proof.
 intros N P. induction P as [x y E|x y z E T I].
 - destruct (a x) as [v|] eqn:A.
   + left. assert (v=y) by (pose proof (proj1 AB x v A); congruence). subst; auto using hit.
   + right. rewrite (unchanged d a x A). apply hit. rewrite (proj2 AB x).
     unfold transport. rewrite A, E. simpl. rewrite (unchanged d a y N). reflexivity.
 - specialize (I N). destruct (a x) as [v|] eqn:A.
   + assert (v=y) by (pose proof (proj1 AB x v A); congruence). subst v.
     rewrite (rho_step x first_ok A). destruct I; eauto using hop.
   + right. rewrite (unchanged d a x A). eapply step_ge.
     * rewrite (proj2 AB x). unfold transport. rewrite A,E. reflexivity.
     * destruct I; [left; apply terminal_unique; auto using first_ok; now right|now right].
Qed.
Lemma partition_paths x r : a r=None ->
 (reaches w x r <-> reaches a x r \/ reaches b (rho d a x) r).
Proof.
 intro N; split; [apply residual_path; auto|].
 intros [A|B].
 - eapply lift_reach; [apply AB|eauto].
 - eapply via; [|apply expand_chain; exact B]. destruct (resolves d a x).
   + left; auto.
   + right. eapply lift_reach; [apply AB|eauto].
Qed.
Lemma disjoint_paths x r : a r=None -> reaches a x r -> reaches b (rho d a x) r -> False.
Proof.
 intros N A B. assert (rho d a x=r) by (apply terminal_unique; auto using first_ok; now right).
 rewrite H in B. exact (free residual_ok B).
Qed.
Lemma compose_resolution x :
 rho d w x = rho (wired d a) b (rho d a x).
Proof.
 set (y:=rho d a x). apply terminal_unique; auto.
 - eapply ge_trans with y.
   + destruct (resolves d a x); [left;auto|right; eapply lift_reach; [apply AB|eauto]].
   + destruct (resolves (wired d a) b y); [left; auto|right; apply expand_chain;auto].
 - apply surviving_b. split; [|apply terminal, residual_ok].
   assert (Y:a y=None) by (apply terminal; apply first_ok).
   destruct (resolves (wired d a) b y) as [E|T]; [rewrite <- E; auto|].
   clear Y. generalize dependent (rho (wired d a) b y).
   intros r H. clearbody y. induction H; auto.
   destruct (residual_wire H) as [_ [v [_ ->]]]. apply terminal;apply first_ok.
Qed.
End Contract.

Lemma filter_length_map (l:list nat) (f:nat->nat) p :
 length (filter p (map f l)) = length (filter (fun x=>p(f x)) l).
Proof.
 induction l as [|x l I]; simpl; auto. destruct (p(f x)); simpl; auto.
Qed.
Theorem stage_budget ar d a b w r : Good ar d -> chain_ok d w ->
 contracts d a b w -> a r=None ->
 load d w r = load d a r + load (wired d a) b r.
Proof.
 intros G W AB N. pose proof (first_ok W AB) as A.
 pose proof (residual_ok W AB) as B.
 unfold load. rewrite (heads_map G (typed A)), filter_length_map.
 apply partition_count; intro x.
 - rewrite (anc_iff r x W),(anc_iff r x A),(anc_iff r (rho d a x) B).
   eapply partition_paths; eauto.
 - rewrite (anc_iff r x A),(anc_iff r (rho d a x) B). eapply (disjoint_paths W AB); eauto.
Qed.
Lemma filter_mono (l:list nat) (p q:nat->bool) :
 (forall x, p x=true -> q x=true) ->
 length (filter p l) <= length (filter q l).
Proof.
 intros K. induction l as [|x l I]; simpl; auto.
 specialize (K x). destruct (p x), (q x); simpl; intuition (try discriminate; try lia).
Qed.
Lemma valid_subset d a w : valid d w -> sub a w -> valid d a.
Proof.
 intros [W K] H. pose proof (sub_ok W H) as A. split; auto.
 intro r. eapply Nat.le_trans; [|apply K].
 apply filter_mono; intro x. rewrite (anc_iff r x A),(anc_iff r x W).
 now apply lift_reach.
Qed.
Lemma load_zero d w r : legal d w -> ~ In r (names d) -> load d w r=0.
Proof.
 intros T N. unfold load. induction (heads d) as [|x l I]; simpl; auto.
 destruct (anc d w r x) eqn:E; auto. unfold anc in E.
 destruct in_dec; [|discriminate]. exfalso. apply N. eapply trace_incl; eauto.
Qed.
Theorem valid_residual ar d a b w : Good ar d -> valid d w ->
 contracts d a b w -> valid (wired d a) b.
Proof.
 intros G [W K] AB. pose proof (residual_ok W AB) as B. split; auto.
 intro r. destruct (a r) as [v|] eqn:E.
 - rewrite (load_zero r (typed B)); [lia|]. rewrite alive. intuition congruence.
 - specialize (K r). rewrite (stage_budget r G W AB E) in K. simpl. lia.
Qed.

(* Only data at surviving vertices matter. *)
Record same (d e:Drag) : Prop := {
 same_names : names d = names e;
 same_labels : forall x, In x (names d) -> lbl d x = lbl e x;
 same_exits : forall x, In x (names d) -> exits d x = exits e x;
 same_roots : forall x, In x (names d) -> roots d x = roots e x
}.
Lemma keep_iff w x : keep w x=false <-> dead w x.
Proof.
 unfold dead,keep. destruct (w x) as [t|]; split; intro H.
 - now exists t.
 - reflexivity.
 - discriminate.
 - destruct H; discriminate.
Qed.
Theorem resolution_determines_output ar d w z :
 Good ar d -> chain_ok d w -> chain_ok d z ->
 (forall x, rho d w x = rho d z x) -> same (wired d w) (wired d z).
Proof.
 intros G W Z Eq.
 assert (K:forall x, keep w x = keep z x).
 { intro x. apply equal_booleans. rewrite !kept, (rho_iff x W), (rho_iff x Z), Eq. tauto. }
 constructor.
 - apply filter_ext. exact K.
 - reflexivity.
 - intros; apply map_ext. apply Eq.
 - intros x X. apply alive in X. destruct X as [X N].
   assert (P:z x=None) by (apply kept; rewrite <- K; apply kept; auto).
   simpl. rewrite (charge_survivor x G W N),(charge_survivor x G Z P).
   f_equal. apply vsum_ext. intros. rewrite K, Eq. reflexivity.
Qed.
Lemma filter_twice (l:list nat) (p q r:nat->bool) :
 (forall x, r x=true <-> p x=true /\ q x=true) ->
 filter q (filter p l) = filter r l.
Proof.
 intros H. induction l as [|x l I]; simpl; auto.
 specialize (H x). destruct (p x), (r x); simpl; rewrite ?I;
 destruct (q x); intuition discriminate.
Qed.
Theorem staged_result ar d a b w :
 Good ar d -> chain_ok d w -> contracts d a b w ->
 same (wired (wired d a) b) (wired d w).
Proof.
 intros G W AB. constructor.
 - apply filter_twice. intro x. rewrite !kept. apply (surviving_b AB).
 - reflexivity.
 - intros. simpl. rewrite map_map. apply map_ext. intro y. symmetry.
   eapply compose_resolution; eauto.
 - intros x X. rewrite !alive in X. destruct X as [[_ N] _].
   simpl. rewrite (stage_budget x G W AB N). lia.
Qed.
Theorem staging ar d a w :
 Good ar d -> valid d w -> sub a w ->
 let b:=transport d a w in
 valid d a /\ valid (wired d a) b /\
 same (wired (wired d a) b) (wired d w) /\
 forall x, rho d w x = rho (wired d a) b (rho d a x).
Proof.
 intros G V S b. assert (AB:contracts d a b w) by (apply transport_contracts;auto).
 split; [eapply valid_subset; eauto|].
 split; [eapply valid_residual; eauto|].
 destruct V. split; [eapply staged_result; eauto|]. eapply compose_resolution; eauto.
Qed.

(* A second valid board, already on the survivors, needs no transport. *)
Definition join (a b:Board) : Board :=
 fun x => match a x with Some y=>Some y | None=>b x end.
Lemma from_first a b : sub a (join a b).
Proof. intros x y E. unfold join; rewrite E; reflexivity. Qed.
Lemma second_survives d a b x y :
 legal (wired d a) b -> b x=Some y -> a x=None /\ a y=None.
Proof.
 intros T E. destruct (T _ _ E) as [X [_ Y]]. rewrite alive in X,Y. tauto.
Qed.
Lemma from_second d a b : legal (wired d a) b -> sub b (join a b).
Proof.
 intros T x y E. destruct (second_survives x T E) as [N _].
 unfold join; rewrite N. assumption.
Qed.
Lemma join_contracts d a b :
 legal (wired d a) b -> contracts d a b (join a b).
Proof.
 intro T. split; [apply from_first|]. intro x.
 unfold transport, join. destruct (a x) as [v|] eqn:E;
 destruct (b x) as [y|] eqn:H; auto;
 destruct (second_survives x T H) as [N P]; try congruence.
 simpl. rewrite (unchanged d a y P); auto.
Qed.
Lemma join_inversion a b x y : join a b x=Some y -> a x=Some y \/ (a x=None /\ b x=Some y).
Proof. unfold join. destruct (a x); intuition discriminate. Qed.
Lemma from_survivor d a b x y :
 legal (wired d a) b -> reaches (join a b) x y -> a x=None ->
 reaches b x y /\ a y=None.
Proof.
 intros T R. induction R as [x y E|x y z E R I]; intro N;
 unfold join in E; rewrite N in E;
 destruct (second_survives x T E) as [_ Y]; eauto using hit.
 specialize (I Y). destruct I. eauto using hop.
Qed.
Lemma to_deleted d a b x y :
 legal (wired d a) b -> reaches (join a b) x y -> a y<>None ->
 reaches a x y.
Proof.
 intros T R. induction R as [x y E|x y z E R I]; intro N;
 destruct (join_inversion a b x E) as [A|[_ B]]; eauto using hit,hop.
 - destruct (second_survives x T B). congruence.
 - destruct (second_survives x T B) as [_ Y].
   destruct (from_survivor T R Y). congruence.
Qed.
Lemma join_ok d a b :
 chain_ok d a -> chain_ok (wired d a) b -> chain_ok d (join a b).
Proof.
 intros A B. split.
 - intros x y H. destruct (join_inversion a b x H) as [E|[_ E]].
   + exact (typed A x E).
   + destruct (typed B x E) as [X [S Y]]. rewrite alive in X,Y. unfold sprout in *.
     simpl in S. tauto.
 - intros x R. destruct (a x) as [v|] eqn:N.
   + apply (free A (x:=x)). eapply to_deleted; [apply B|exact R|congruence].
   + exact (free B (proj1 (from_survivor (typed B) R N))).
Qed.
Theorem join_valid ar d a b :
 Good ar d -> valid d a -> valid (wired d a) b -> valid d (join a b).
Proof.
 intros G [A K] [B L]. pose proof (join_ok A B) as W. split; auto.
 intro r. destruct (a r) as [v|] eqn:E.
 - eapply Nat.le_trans; [|apply K]. apply filter_mono. intro x.
   rewrite (anc_iff r x W),(anc_iff r x A). intro T.
   eapply to_deleted; [apply B|exact T|congruence].
 - rewrite (stage_budget r G W (join_contracts (typed B)) E).
   specialize (K r); specialize (L r); simpl in L; lia.
Qed.
Theorem converse_staging ar d a b :
 Good ar d -> valid d a -> valid (wired d a) b ->
 valid d (join a b) /\ same (wired (wired d a) b) (wired d (join a b)) /\
 forall x, rho d (join a b) x = rho (wired d a) b (rho d a x).
Proof.
 intros G A B. pose proof (join_valid G A B) as V.
 assert (C:contracts d a b (join a b)) by (apply join_contracts;apply (proj1 B)).
 split; auto. split.
 - eapply staged_result; [apply G|apply V|apply C].
 - apply compose_resolution; [apply V|apply C].
Qed.

(* Single-wire evaluation and the original upstream-first algorithm. *)
Definition one (w:Board) s : Board := fun x=>if Nat.eq_dec x s then w s else None.
Definition without (w:Board) s : Board := fun x=>if Nat.eq_dec x s then None else w x.
Definition maximal (w:Board) s := forall x, w x <> Some s.
Lemma one_subset w s : sub (one w s) w.
Proof. intros x y H. unfold one in H. destruct (Nat.eq_dec x s); congruence. Qed.
Lemma one_inversion w s x y : one w s x=Some y -> x=s /\ w s=Some y.
Proof. unfold one. destruct (Nat.eq_dec x s); intuition congruence. Qed.
Lemma one_wire w s t : w s=Some t -> one w s s=Some t.
Proof. unfold one; destruct (Nat.eq_dec s s); congruence. Qed.
Lemma one_other w s x : x<>s -> one w s x=None.
Proof. unfold one; destruct (Nat.eq_dec x s); congruence. Qed.
Lemma maximal_contract d w s : maximal w s -> contracts d (one w s) (without w s) w.
Proof.
 intro M. split; [apply one_subset|]. intro x.
 unfold transport,without,one at 1. destruct (Nat.eq_dec x s) as [->|N].
 - destruct (w s); reflexivity.
 - destruct (w x) as [y|] eqn:E; auto. simpl.
   rewrite unchanged; auto. apply one_other. specialize (M x); congruence.
Qed.
Lemma one_resolves d w s t x : chain_ok d (one w s) -> w s=Some t ->
 rho d (one w s) x = if Nat.eq_dec x s then t else x.
Proof.
 intros C E. destruct (Nat.eq_dec x s) as [->|N].
 - apply terminal_unique; auto. right. apply hit, one_wire; auto.
   apply one_other. intros ->. apply (free C (x:=s)). apply hit,one_wire; auto.
 - apply unchanged, one_other; auto.
Qed.
Lemma one_path d w s t x r : chain_ok d (one w s) -> w s=Some t ->
 (reaches (one w s) x r <-> x=s /\ r=t).
Proof.
 intros C E. split.
 - intros H. destruct (split_reach H) as [u [U G]].
   destruct (one_inversion w s x U) as [X U']. assert (u=t) by congruence. subst u.
   split; auto. symmetry. eapply ge_stop; [|exact G].
   apply one_other; intros ->. apply (free C (x:=s)). apply hit, one_wire; auto.
 - intros [-> ->]. apply hit, one_wire;auto.
Qed.
Theorem one_charge d w s t r : chain_ok d (one w s) -> w s=Some t ->
 load d (one w s) r = if Nat.eq_dec r t then pred d s else 0.
Proof.
 intros C E. unfold load, pred. rewrite count_direct.
 induction (heads d) as [|x l IH]; simpl; [now destruct Nat.eq_dec|].
 assert (A: anc d (one w s) r x=true <-> x=s /\ r=t).
 { rewrite (anc_iff r x C). apply (@one_path d w s t x r C E). }
 destruct (Nat.eq_dec r t), (anc d (one w s) r x) eqn:U, (Nat.eqb x s) eqn:B;
 simpl; try rewrite IH; auto; (apply Nat.eqb_eq in B || apply Nat.eqb_neq in B);
 intuition congruence.
Qed.
Theorem singleton_capacity d w s t : legal d (one w s) -> s<>t -> w s=Some t ->
 (valid d (one w s) <-> pred d s <= roots d t).
Proof.
 intros T N E. assert (C:chain_ok d (one w s)).
 { split; auto. intros x H. destruct (split_reach H) as [y [A G]].
   destruct (one_inversion w s x A) as [-> Y].
   assert (y=t) by congruence. subst y. apply N. symmetry.
   eapply ge_stop; [|exact G]. apply one_other; congruence. }
 split.
 - intros [_ K]. specialize (K t). rewrite (@one_charge d w s t t C E) in K.
   destruct Nat.eq_dec; congruence.
 - intro K. split; auto. intro r. rewrite (@one_charge d w s t r C E).
   destruct Nat.eq_dec; [subst;auto|lia].
Qed.
Theorem maximal_residual ar d w s : Good ar d -> valid d w -> maximal w s ->
 valid d (one w s) /\ valid (wired d (one w s)) (without w s).
Proof.
 intros G V M. split.
 - eapply valid_subset; [exact V|apply one_subset].
 - eapply valid_residual; [exact G|exact V|apply maximal_contract; auto].
Qed.

Lemma filter_strict (l:list nat) (p q:nat->bool) x :
 (forall y, p y=true -> q y=true) -> In x l -> p x=false -> q x=true ->
 length (filter p l) < length (filter q l).
Proof.
 intros H. induction l as [|y l I]; simpl; [tauto|].
 intros [->|T] P Q.
 - rewrite P,Q. simpl. apply Nat.lt_succ_r. apply filter_mono. auto.
 - specialize (I T P Q). specialize (H y). destruct (p y),(q y); simpl; intuition (try discriminate;try lia).
Qed.
Definition measure d w x := length (filter (anc d w x) (names d)).
Lemma decreases d w x y : chain_ok d w -> w x=Some y -> measure d w x < measure d w y.
Proof.
 intros C E. apply filter_strict with (x:=x).
 - intro z. rewrite (anc_iff x z C),(anc_iff y z C).
   intro H. eapply trans; [exact H|now apply hit].
 - apply (typed C x E).
 - destruct (anc d w x x) eqn:H; auto. exfalso. apply (free C (x:=x)).
   now apply (anc_iff x x C).
 - apply (anc_iff y x C), hit. auto.
Qed.
Lemma upstream d w x : legal d w -> maximal w x \/ exists y, w y=Some x.
Proof.
 intros T.
 destruct (in_dec Nat.eq_dec x (flat_map
  (fun y=>match w y with Some z=>[z] | None=>[] end) (names d))) as [I|N].
 - apply in_flat_map in I. destruct I as [y [Y H]]. right; exists y.
   destruct (w y); simpl in H; intuition congruence.
 - left. intros y E. apply N. apply in_flat_map. exists y. split.
   + apply (T _ _ E).
   + rewrite E. simpl. auto.
Qed.
Lemma has_maximal d w x : chain_ok d w -> dead w x ->
 exists s, dead w s /\ maximal w s.
Proof.
 intros C. remember (measure d w x) as n eqn:E.
 revert x E. induction n using lt_wf_ind. intros x E X.
 destruct (upstream x (typed C)) as [M|[y Y]]; [exists x;auto|].
 apply (H (measure d w y)) with (x:=y); [subst; eapply decreases; eauto|auto|exists x;auto].
Qed.
Lemma active_dec d w : legal d w -> (forall x, w x=None) \/ exists x, dead w x.
Proof.
 intro T. destruct (filter (fun x=>negb (keep w x)) (names d)) as [|x l] eqn:E.
 - left. intro x. destruct (w x) as [v|] eqn:F; auto. exfalso.
   assert (In x (filter (fun x=>negb (keep w x)) (names d))).
   { apply filter_In. split; [apply (T _ _ F)|]. apply negb_true_iff, keep_iff. exists v;auto. }
   rewrite E in H; auto.
 - right. exists x. apply keep_iff, negb_true_iff.
   assert (I:In x (filter (fun x=>negb (keep w x)) (names d))) by (rewrite E; left;auto).
   apply filter_In in I. tauto.
Qed.
Lemma fewer d w s : legal d w -> dead w s ->
 length (names (wired d (one w s))) < length (names d).
Proof.
 intros T [v E]. pose proof (proj1 (T _ _ E)) as X.
 assert (H:length (filter (keep (one w s)) (names d)) <
           length (filter (fun _=>true) (names d))).
 { eapply filter_strict with (x:=s); auto. apply keep_iff. exists v. apply one_wire; auto. }
 assert (F:forall l:list nat, filter (fun _=>true) l=l) by (induction l; simpl; congruence). rewrite F in H; exact H.
Qed.

Theorem elementary ar d w s t : Good ar d -> valid d w -> w s=Some t ->
 let e:=wired d (one w s) in
 (forall x, In x (names e) <-> In x (names d) /\ x<>s) /\
 (forall x, lbl e x=lbl d x) /\
 (forall x, exits e x=map (fun y=>if Nat.eq_dec y s then t else y) (exits d x)) /\
 (forall r, roots e r = if Nat.eq_dec r t then roots d r - pred d s else roots d r) /\
 (forall r, In r (names e) -> pred e r + roots e r = pred d r + roots d r).
Proof.
 intros G V E e. pose proof (valid_subset V (one_subset w s)) as U.
 pose proof (proj1 U) as C. split.
 - intros x. unfold e. rewrite alive. unfold one. destruct (Nat.eq_dec x s); intuition congruence.
 - split; [reflexivity|]. split.
   + intros x. apply map_ext. intro y. exact (@one_resolves d w s t y C E).
   + split.
     * intros r. unfold e. simpl. rewrite (@one_charge d w s t r C E).
       destruct Nat.eq_dec; lia.
     * intros r R. apply alive in R. apply (indegree_preserved r G U (proj2 R)).
Qed.

(* An evaluation records the output drag and the resolution of every name.
   No ordering is imposed between distinct maximal origins. *)
Inductive Runs : Drag -> Board -> Drag -> (nat->nat) -> Prop :=
 | stop d w : (forall x, w x=None) -> Runs d w d (fun x=>x)
 | run_wire d w s e f : dead w s -> maximal w s ->
    Runs (wired d (one w s)) (without w s) e f ->
    Runs d w e (fun x=>f (rho d (one w s) x)).

Theorem runs_exist ar d w :
 Good ar d -> valid d w -> exists e f, Runs d w e f.
Proof.
 remember (length (names d)) as n eqn:E. revert d w E.
 induction n using lt_wf_ind. intros d w E G V.
 pose proof (typed (proj1 V)) as T.
 destruct (active_dec T) as [N|[x X]].
 - eexists; eexists. apply stop;auto.
 - destruct (has_maximal (proj1 V) X) as [s [S M]].
   destruct (maximal_residual G V M) as [A B].
   assert (L:length (names (wired d (one w s))) < n) by
     (rewrite E; apply fewer; auto).
   destruct (H _ L _ _ eq_refl (well_formed G (proj1 A)) B) as [e [f R]].
   eexists; eexists. eapply run_wire; eauto.
Qed.
Lemma same_trans d e g : same d e -> same e g -> same d g.
Proof.
 intros [N L X R] [N' L' X' R']. constructor; [congruence| | |];
 intros x H; rewrite ?(L _ H),?(X _ H),?(R _ H); rewrite N in H;auto.
Qed.
Lemma same_sym d e : same d e -> same e d.
Proof.
 intros [N L X R]. constructor; [congruence| | |];
 intros x H; rewrite <- N in H; symmetry;auto.
Qed.
Lemma idle d w : (forall x, w x=None) -> same d (wired d w).
Proof.
 intro N. constructor.
 - simpl. induction (names d) as [|x l I]; simpl; auto.
   rewrite (proj2 (kept w x) (N x)), <- I; auto.
 - reflexivity.
 - intros x X. simpl. symmetry. rewrite <- (map_id (exits d x)) at 2.
   apply map_ext. intro y. apply unchanged;auto.
 - intros x X. simpl.
   assert (H: load d w x=0).
   { unfold load. induction (heads d) as [|y l I]; simpl;auto.
     unfold anc at 1. unfold limit at 1. simpl. rewrite N. auto. }
   lia.
Qed.
Theorem run_agrees ar d w e f : Runs d w e f -> Good ar d -> valid d w ->
 same e (wired d w) /\ forall x, f x = rho d w x.
Proof.
 intro R; induction R as [d w N|d w s e f X M R IH]; intros G V.
 - split; [apply idle;auto|]. intro x. symmetry. apply unchanged;auto.
 - destruct (maximal_residual G V M) as [A B].
   destruct (IH (well_formed G (proj1 A)) B) as [I J].
   pose proof (maximal_contract d M) as K. split.
   + eapply same_trans; [exact I|]. exact (staged_result G (proj1 V) K).
   + intro x. rewrite J. symmetry. eapply compose_resolution; [apply V|exact K].
Qed.
Theorem run_unique ar d w e1 e2 f1 f2 :
 Good ar d -> valid d w -> Runs d w e1 f1 -> Runs d w e2 f2 ->
 same e1 e2 /\ forall x, f1 x=f2 x.
Proof.
 intros G V R S. destruct (run_agrees R G V) as [I J].
 destruct (run_agrees S G V) as [K L]. split.
 - exact (same_trans I (same_sym K)).
 - intro x. rewrite J,L;auto.
Qed.

(* Composition on a given sum. The theorem uses only the carrier and
   adjacency clauses of the sum. In particular no disjointness assumption
   is made about the operands. The input roots are read directly in S. *)
Definition part (d s:Drag) := forall x, In x (names d) ->
   lbl s x = lbl d x /\ exits s x = exits d x.
Record union_data (d e s:Drag) : Prop := {
 either_side : forall x, In x (names s) <-> In x (names d) \/ In x (names e);
 part_left : part d s;
 part_right : part e s
}.
Definition composition_description (d e s:Drag) (w:Board) (f:Drag) :=
 (forall x, In x (names f) <-> (In x (names d) \/ In x (names e)) /\ ~dead w x) /\
 (forall x, In x (names f) -> (sprout f x <-> sprout s x)) /\
 (forall x, In x (names f) -> roots f x=roots s x - Q s w x) /\
 (forall x, In x (names d) -> In x (names f) ->
       lbl f x=lbl d x /\ exits f x=map (rho s w) (exits d x)) /\
 (forall x, In x (names e) -> In x (names f) ->
       lbl f x=lbl e x /\ exits f x=map (rho s w) (exits e x)).
Theorem composition ar d e s w :
 Good ar s -> union_data d e s -> valid s w ->
 composition_description d e s w (wired s w).
Proof.
 intros G [U D E] V. split.
 - intro x. rewrite alive,U. assert (K:w x=None <-> ~dead w x).
   { unfold dead. split. intros N [y H];congruence. intro H. destruct (w x) as [v|]; auto. exfalso. apply H. exists v;auto. } now rewrite K.
 - split; [intros; reflexivity|]. split.
   + intros x X. apply alive in X. apply (final_counts x G V (proj2 X)).
   + split; intros x X _; simpl.
     * destruct (D x X) as [L K]. rewrite L,K; auto.
     * destruct (E x X) as [L K]. rewrite L,K; auto.
Qed.
