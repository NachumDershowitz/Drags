(* Section 8. Finite ordered term trees. The arity is implicit in the
   list of children. Distinct occurrences of a label are separate leaves. *)
From Coq Require Import Arith List Lia Sorting.Permutation.
Require Wiring Sharing.
Import ListNotations.
Module TermDrag.

Inductive tree : Type :=
| spr : nat -> tree
| op : nat -> forest -> tree
with forest : Type :=
| empty : forest
| join : tree -> forest -> forest.
Scheme tr_ind := Induction for tree Sort Prop
with fr_ind := Induction for forest Sort Prop.
Combined Scheme tf_ind from tr_ind, fr_ind.

Fixpoint vars (t : tree) : list nat :=
  match t with spr x => [x] | op _ f => fvars f end
with fvars (f : forest) : list nat :=
  match f with empty => [] | join t g => vars t ++ fvars g end.

Definition subst := nat -> tree.
Fixpoint inst (s : subst) (t : tree) : tree :=
  match t with spr x => s x | op a f => op a (finst s f) end
with finst (s : subst) (f : forest) : forest :=
  match f with empty => empty | join t g => join (inst s t) (finst s g) end.

Lemma comp (s u : subst) :
  (forall t, inst u (inst s t) = inst (fun x => inst u (s x)) t) /\
  (forall f, finst u (finst s f) = finst (fun x => inst u (s x)) f).
Proof. apply tf_ind; simpl; intros; congruence. Qed.

Lemma variables (s : subst) :
  (forall t, vars (inst s t) = flat_map (fun x => vars (s x)) (vars t)) /\
  (forall f, fvars (finst s f) = flat_map (fun x => vars (s x)) (fvars f)).
Proof.
  apply tf_ind; simpl; intros; try rewrite app_nil_r;
    try rewrite flat_map_app; congruence.
Qed.

Lemma var_image (s : subst) t y :
  In y (vars (inst s t)) <-> exists x, In x (vars t) /\ In y (vars (s x)).
Proof. rewrite (proj1 (variables s)), in_flat_map. reflexivity. Qed.

Fixpoint cat (f g : forest) : forest :=
  match f with empty => g | join t r => join t (cat r g) end.
Lemma vcat f g : fvars (cat f g) = fvars f ++ fvars g.
Proof. induction f; simpl; auto. rewrite IHf,app_assoc. reflexivity. Qed.

(* Parents and ordered siblings encode a single hole position. *)
Inductive context :=
| root
| down : nat -> forest -> context -> forest -> context.

Fixpoint fill (K : context) (t : tree) : tree :=
  match K with
  | root => t
  | down a f k g => op a (cat f (join (fill k t) g))
  end.

Definition outside (K : context) := vars (fill K (op 0 empty)).
Lemma fill_names K t y :
  In y (vars (fill K t)) <-> In y (outside K) \/ In y (vars t).
Proof.
  unfold outside. induction K; simpl.
  - tauto.
  - rewrite !vcat. simpl. rewrite !in_app_iff, IHK. tauto.
Qed.

Definition internal (t : tree) :=
  match t with spr _ => False | op _ _ => True end.
Definition good_rule (l r : tree) :=
  internal l /\ forall x, In x (vars r) -> In x (vars l).
Definition term_step (l r s t : tree) :=
  exists (K : context) (u : subst),
    s = fill K (inst u l) /\ t = fill K (inst u r).

(* A bound leaf takes a complete copy exactly once. Free leaves retain
   their names. Two equal terms in the inventory are two separate resources. *)
Definition table := nat -> option tree.
Definition read (b : table) (x : nat) :=
  match b x with Some t => t | None => spr x end.
Definition take (b : table) (x : nat) :=
  match b x with Some t => [t] | None => [] end.
Definition inventory b p := flat_map (take b) (vars p).

Inductive wire (b : table) : tree -> tree -> list tree -> Prop :=
| free : forall x, b x = None -> wire b (spr x) (spr x) []
| bound : forall x t, b x = Some t -> wire b (spr x) t [t]
| node : forall a f g m, wires b f g m -> wire b (op a f) (op a g) m
with wires (b : table) : forest -> forest -> list tree -> Prop :=
| nil_w : wires b empty empty []
| cons_w : forall p t f g m n, wire b p t m -> wires b f g n ->
    wires b (join p f) (join t g) (m ++ n).
Scheme wire_ind' := Induction for wire Sort Prop
with wires_ind' := Induction for wires Sort Prop.
Combined Scheme board_ind from wire_ind', wires_ind'.

Lemma readout b :
  (forall p t m, wire b p t m -> t = inst (read b) p /\ m = inventory b p) /\
  (forall f g m, wires b f g m ->
      g = finst (read b) f /\ m = flat_map (take b) (fvars f)).
Proof.
  apply board_ind; unfold inventory; simpl; intros.
  - unfold read,take. rewrite e. auto.
  - unfold read,take. rewrite e. auto.
  - destruct H. split; congruence.
  - auto.
  - destruct H,H0. rewrite flat_map_app. split; congruence.
Qed.
Lemma assemble b :
  (forall p, wire b p (inst (read b) p) (inventory b p)) /\
  (forall f, wires b f (finst (read b) f) (flat_map (take b) (fvars f))).
Proof.
  apply tf_ind; unfold inventory; simpl; intros.
  - unfold read,take. destruct (b n) eqn:E; simpl; constructor; assumption.
  - constructor; assumption.
  - constructor.
  - rewrite flat_map_app. constructor; assumption.
Qed.

(* Active labels may not occur free above the hole or in a supplied copy. *)
Definition clean (b : table) (K : context) (m : list tree) :=
  forall x, In x (outside K) \/ (exists v, In v m /\ In x (vars v)) -> b x = None.
Definition product (b : table) (K : context) (p s : tree) (m : list tree) :=
  clean b K m /\ exists t, wire b p t m /\ s = fill K t.

Lemma product_spec b K p s m :
  product b K p s m <->
  clean b K m /\ s = fill K (inst (read b) p) /\ m = inventory b p.
Proof.
  split.
  - intros [D [t [W ->]]]. destruct (proj1 (readout b) _ _ _ W) as [-> ->]. auto.
  - intros [D [-> ->]]. split; [exact D|]. eexists; split; [apply (proj1 (assemble b))|auto].
Qed.

Lemma recover_clean b K p s :
  s = fill K (inst (read b) p) ->
  (forall x, In x (vars s) -> b x = None) ->
  clean b K (inventory b p).
Proof.
  intros -> H x [E|[v [M V]]]; apply H; apply fill_names; [now left|right].
  apply var_image. unfold inventory in M. apply in_flat_map in M.
  destruct M as [y [Y J]]. exists y; split; auto.
  unfold take in J. unfold read. destruct (b y) as [u|]; simpl in J; [|contradiction].
  destruct J as [->|[]]; assumption.
Qed.

Lemma agree s u :
 (forall t, (forall x, In x (vars t) -> s x = u x) -> inst s t = inst u t) /\
 (forall f, (forall x, In x (fvars f) -> s x = u x) -> finst s f = finst u f).
Proof.
  apply tf_ind; simpl; intros.
  - apply H; auto.
  - f_equal. auto.
  - auto.
  - f_equal; [apply H | apply H0]; intros; apply H1; apply in_app_iff; auto.
Qed.
Lemma no_change s :
 (forall t, (forall x, In x (vars t) -> s x = spr x) -> inst s t = t) /\
 (forall f, (forall x, In x (fvars f) -> s x = spr x) -> finst s f = f).
Proof.
  apply tf_ind; simpl; intros.
  - apply H; auto.
  - f_equal. auto.
  - auto.
  - f_equal; [apply H | apply H0]; intros; apply H1; apply in_app_iff; auto.
Qed.

Definition all_bound p u : table :=
  fun x => if in_dec Nat.eq_dec x (vars p) then Some (u x) else None.
Definition fresh (p s : tree) := forall x, In x (vars p) -> ~In x (vars s).

(* Lemma 92. Matching at the position represented by the hole K.
   The multiset of consumed components is recorded as a list in exit order. *)
Theorem lemma92 p s K :
  internal p -> fresh p s ->
  ( (exists u, s = fill K (inst u p)) <->
    exists u, (forall x y, In x (vars p) -> In y (vars (u x)) -> In y (vars s))
       /\ product (all_bound p u) K p s (map u (vars p)) ).
Proof.
  intros _ H. split.
  - intros [u E]. exists u; split.
    + intros x y X Y. rewrite E. apply fill_names. right. apply var_image. eauto.
    + assert (A : s = fill K (inst (read (all_bound p u)) p)).
      { rewrite E. f_equal. apply (proj1 (agree _ _)).
        intros x X. unfold read,all_bound. destruct (in_dec Nat.eq_dec x (vars p)); tauto. }
      assert (I : map u (vars p) = inventory (all_bound p u) p).
      { unfold inventory. generalize (incl_refl (vars p)). generalize (vars p) at 1 3 4.
        intros l. induction l as [|x l IH]; simpl; auto.
        intros Hl. unfold take at 1. unfold all_bound at 1.
        destruct (in_dec Nat.eq_dec x (vars p)) as [|Hn].
        - simpl. f_equal. apply IH. intros y Y; apply Hl; now right.
        - exfalso. apply Hn,Hl. now left. }
      apply product_spec. rewrite I. repeat split; auto.
      eapply recover_clean; [exact A|].
      intros x X. unfold all_bound. destruct (in_dec Nat.eq_dec x (vars p)); [exfalso; eapply H; eauto|auto].
  - intros [u [_ P]]. apply product_spec in P. destruct P as [_ [E _]]. eauto.
Qed.

(* An equal multiplicity label can be paired across occurrences by a
   permutation. All remaining variables are instantiated in the schema. *)
Definition occ t x := count_occ Nat.eq_dec (vars t) x.
Definition paired l r x := Nat.eqb (occ l x) (occ r x).
Definition changed l r x := paired l r x = false.

Lemma counted (m : list nat) f x :
  count_occ Nat.eq_dec (filter f m) x =
    if f x then count_occ Nat.eq_dec m x else 0.
Proof.
  induction m as [|y m IH]; simpl; [now destruct (f x)|].
  destruct (Nat.eq_dec y x) as [->|N].
  - destruct (f x) eqn:F; simpl; rewrite IH; try rewrite F;
      try destruct (Nat.eq_dec x x); congruence.
  - destruct (f y); simpl; rewrite IH; try destruct (Nat.eq_dec y x); congruence.
Qed.

Lemma pairing l r :
  Permutation (filter (paired l r) (vars l)) (filter (paired l r) (vars r)).
Proof.
  apply (proj2 (Permutation_count_occ Nat.eq_dec _ _)). intros x.
  rewrite !counted. destruct (paired l r x) eqn:E; auto.
  apply Nat.eqb_eq in E. exact E.
Qed.

Definition specializes l r (d : subst) :=
  exists ren : nat -> nat,
   (forall x y, ren x = ren y -> x = y) /\
   (forall x, paired l r x = true -> d x = spr (ren x)) /\
   (forall x y, paired l r x = true -> changed l r y -> ~ In (ren x) (vars (d y))).

(* Both sides use one hole and the same multiset of supplied terms.
   Which copy is used and in which order need not coincide. *)
Definition tree_step (l r s t : tree) :=
  exists (d : subst) (K : context) (b : table) (m n : list tree),
    specializes l r d /\
    product b K (inst d l) s m /\ product b K (inst d r) t n /\ Permutation m n.

Definition split_rule l r (u : subst) N : subst :=
  fun x => if paired l r x then spr (N+x) else u x.
Definition connect (u : subst) N : table :=
  fun y => if N <=? y then Some (u (y-N)) else None.

Lemma finite_names (m : list nat) : exists N, forall y, In y m -> y < N.
Proof.
  induction m as [|x m [n H]].
  - exists 0. simpl; tauto.
  - exists (S (x+n)). intros y [<-|I]; [lia|specialize (H y I); lia].
Qed.

Lemma specializes_split l r u N
   (H : forall y, In y (vars (inst u l)) \/ In y (vars (inst u r)) -> y < N) :
  specializes l r (split_rule l r u N).
Proof.
  exists (Nat.add N). split; [intros;lia|]. split.
  - intros x X. unfold split_rule; rewrite X; auto.
  - intros x y X Y. unfold changed in Y. unfold split_rule. rewrite Y.
    intro I. assert (E : In y (vars l) \/ In y (vars r)).
    { unfold paired,occ in Y. apply Nat.eqb_neq in Y.
      rewrite (count_occ_In Nat.eq_dec), (count_occ_In Nat.eq_dec (vars r)). lia. }
    assert (N+x<N) by (apply H; rewrite !var_image; destruct E; [left|right]; eauto).
    lia.
Qed.

Lemma inactive b p (H : forall y, In y (vars p) -> b y = None) :
  inventory b p = [].
Proof.
  unfold inventory. revert H. generalize (vars p). intros m.
  induction m as [|x m IH]; simpl; auto. intros H.
  unfold take at 1. rewrite (H x (or_introl eq_refl)). simpl.
  apply IH. intros; apply H; auto.
Qed.

Lemma flat_filter {A B : Type} (m:list A) (f:A->bool) (u:A->B) (h:A->list B) :
 (forall x, In x m -> h x = if f x then [u x] else []) ->
 flat_map h m = map u (filter f m).
Proof.
  induction m as [|x m IH]; simpl; auto. intro H.
  rewrite H by auto. rewrite IH by (intros; apply H; auto). destruct (f x); auto.
Qed.

Lemma flat_assoc {A B C : Type} (g:B->list C) (f:A->list B) m :
  flat_map g (flat_map f m) = flat_map (fun x => flat_map g (f x)) m.
Proof. induction m; simpl; auto. now rewrite flat_map_app, IHm. Qed.

Lemma decompose_term l r u N w
  (H : forall y, In y (vars (inst u w)) -> y < N) :
  inst (read (connect u N)) (inst (split_rule l r u N) w) = inst u w /\
  inventory (connect u N) (inst (split_rule l r u N) w) =
     map u (filter (paired l r) (vars w)).
Proof.
  assert (bound_inactive : forall x, In x (vars w) ->
     forall y, In y (vars (u x)) -> connect u N y = None).
  { intros x X y Y. assert (y<N) by (apply H; apply var_image; eauto).
    unfold connect. rewrite (proj2 (Nat.leb_gt _ _) H0); auto. }
  assert (B : forall x, connect u N (N+x) = Some (u x)).
  { intros. unfold connect. rewrite (proj2 (Nat.leb_le N (N+x)) ltac:(lia)).
    replace (N+x-N) with x by lia. reflexivity. }
  split.
  - rewrite (proj1 (comp _ _)). apply (proj1 (agree _ _)).
    intros x X. unfold split_rule. destruct (paired l r x).
    + simpl. unfold read. now rewrite B.
    + apply (proj1 (no_change _)). intros y Y. unfold read.
      rewrite (bound_inactive x X y Y). auto.
  - unfold inventory. rewrite (proj1 (variables _)).
    rewrite flat_assoc.
    apply flat_filter. intros x X. unfold split_rule. destruct (paired l r x).
    + simpl. unfold take. now rewrite B.
    + apply inactive. exact (bound_inactive x X).
Qed.

(* Theorem 93 for the occurrence model. N is computed by a finite
   bound on the labels of the two endpoints, so arbitrary substitutions,
   including ones with passive variables also in the context, are allowed. *)
Theorem theorem93 l r s t :
  good_rule l r -> term_step l r s t -> tree_step l r s t.
Proof.
  intros _ [K [u [-> ->]]].
  destruct (finite_names (vars (fill K (inst u l)) ++ vars (fill K (inst u r))))
    as [N H].
  assert (H1 : forall y, In y (vars (inst u l)) -> y<N).
  { intros; apply H,in_app_iff. left. apply fill_names; auto. }
  assert (H2 : forall y, In y (vars (inst u r)) -> y<N).
  { intros; apply H,in_app_iff. right. apply fill_names; auto. }
  assert (U : forall y,
     In y (vars (fill K (inst u l))) \/ In y (vars (fill K (inst u r))) ->
     connect u N y = None).
  { intros y I. unfold connect. rewrite (proj2 (Nat.leb_gt N y)
      (H y (proj2 (in_app_iff _ _ _) I))). auto. }
  destruct (decompose_term l r u N l H1) as [A C].
  destruct (decompose_term l r u N r H2) as [B D].
  exists (split_rule l r u N), K, (connect u N),
    (inventory (connect u N) (inst (split_rule l r u N) l)),
    (inventory (connect u N) (inst (split_rule l r u N) r)).
  split; [apply specializes_split; intros y [I|I]; auto|].
  split.
  - apply product_spec. split.
    + eapply recover_clean with (s:=fill K (inst u l)); [now rewrite A|intros; apply U; auto].
    + now rewrite A.
  - split.
    + apply product_spec. split.
      * eapply recover_clean with (s:=fill K (inst u r)); [now rewrite B|intros; apply U; auto].
      * now rewrite B.
    + rewrite C,D. apply Permutation_map. apply pairing.
Qed.

Theorem lemma94 l r s t :
  tree_step l r s t -> term_step l r s t.
Proof.
  intros [d [K [b [m [n [_ [L [R _]]]]]]]].
  apply product_spec in L. apply product_spec in R.
  destruct L as [_ [A _]], R as [_ [B _]].
  rewrite (proj1 (comp _ _)) in A,B.
  unfold term_step. eauto.
Qed.

Corollary correspondence l r s t :
  good_rule l r -> (term_step l r s t <-> tree_step l r s t).
Proof. intro H. split; [now apply theorem93|apply lemma94]. Qed.

(* Pairing obstruction for the uninstantiated rule f(x) -> g(x,x). *)
Lemma unequal_copies x f g b v :
  b x = Some v ->
  ~ Permutation (inventory b (op f (join (spr x) empty)))
                (inventory b (op g (join (spr x) (join (spr x) empty)))).
Proof.
  intros H P. apply Permutation_length in P.
  unfold inventory in P; simpl in P. unfold take in P. rewrite H in P.
  discriminate.
Qed.

(* From actual switchboards to the substitution used in the converse.
   G is the sum of the pattern and the context. An output carries a finite
   reading at each surviving vertex, with the strict height of a subtree.
   No reading or height is required on the (possibly cyclic) initial context. *)
Module W := Wiring.
Module Sg := Sharing.
Set Implicit Arguments.
Fixpoint kids (l : list tree) : forest :=
  match l with [] => empty | x::r => join x (kids r) end.
Definition roll (a : nat + nat) (l : list tree) :=
  match a with inl f => op f (kids l) | inr x => spr x end.
Lemma subst_kids u l :
  finst u (kids l) = kids (map (inst u) l).
Proof. induction l; simpl; congruence. Qed.

Record reading (D:W.Drag) := {
  value : nat -> tree;
  height : nat -> nat;
  ordered : forall x, Sg.live D x ->
    value x = roll (W.lbl D x) (map value (W.exits D x));
  descends : forall x y, Sg.live D x -> In y (W.exits D x) ->
    height y < height x
}.

Lemma all_read (l k : list nat) (f g : nat -> tree) (R : nat -> nat -> Prop) :
  Forall2 R l k ->
  (forall x y, In x l -> In y k -> R x y -> f x = g y) -> map f l = map g k.
Proof.
  induction 1 as [|x y l k A B IH]; simpl; auto. intros D. f_equal; auto.
Qed.

Lemma finite_bisim G H (a:reading G) (b:reading H) x y :
  Sg.bisim G H x y -> value a x = value b y.
Proof.
  remember (height a x) as n. revert x y Heqn.
  induction n using lt_wf_ind. intros x y E B.
  destruct (Sg.bisim_step B) as (L & R & D & A).
  rewrite (ordered a x L),(ordered b y R). unfold Sg.label in D. rewrite D.
  f_equal. eapply all_read; [exact A|]. intros i j I J F.
  eapply H0; [rewrite E; apply (descends a x i L I)|reflexivity|auto].
Qed.

(* A side of a match, with its pattern singled out by member. A context
   wire must go to the unique head. Other parts of the drag definition
   such as root capacity are unnecessary for the following implication. *)
Record side := {
  src : W.Drag;
  bd : W.Board;
  member : nat -> bool;
  hd : nat;
  yes : member hd = true;
  ok : Sg.graph_ok src;
  legal : W.valid src bd;
  coh : Sg.coherent src bd;
  photo : reading (W.wired src bd);
  head_in : Sg.live src hd;
  same_part : forall x y, Sg.live src x -> In y (W.exits src x) ->
      member x = member y;
  boundary : forall x y, bd x = Some y ->
    if member x then member y = false else y = hd
}.
Definition val (A:side) x := value (photo A) (W.rho (src A) (bd A) x).
Definition ht (A:side) x := height (photo A) (W.rho (src A) (bd A) x).
Lemma local_value A x : Sg.live (src A) x -> bd A x = None ->
     val A x = roll (W.lbl (src A) x) (map (val A) (W.exits (src A) x)).
Proof.
  intros L N. unfold val. rewrite W.unchanged by auto.
  rewrite ordered; [simpl; now rewrite map_map|apply W.alive; auto].
Qed.
Lemma local_decrease A x y : Sg.live (src A) x -> bd A x = None ->
  In y (W.exits (src A) x) -> ht A y < ht A x.
Proof.
  intros L N I. unfold ht. rewrite (W.unchanged _ _ _ N).
  apply descends; [apply W.alive; auto|apply in_map; auto].
Qed.
Lemma through A x y : bd A x = Some y -> val A x = val A y /\ ht A x = ht A y.
Proof. intros E. unfold val,ht. rewrite (@W.rho_step (src A) (bd A) x y (proj1 (legal A)) E); auto. Qed.
Lemma label_resolved A x y a :
  Sg.live (src A) x -> Sg.live (src A) y ->
  W.lbl (src A) x = inr a -> W.lbl (src A) y = inr a -> val A x = val A y.
Proof.
  intros L R X Y. apply finite_bisim.
  apply Sg.Lemma47_coherent. apply coh.
  eapply Sg.sprouts_match; eauto using ok.
Qed.

Definition ctx A x := Sg.live (src A) x /\ member A x = false.
Definition occ_at A x a := Sg.live (src A) x /\ member A x = true /\ W.lbl (src A) x = inr a.

Record compatible (A B:side) : Prop := {
  common : forall x, ctx A x <-> ctx B x;
  names_agree : forall x, ctx A x ->
      W.lbl (src A) x = W.lbl (src B) x /\ W.exits (src A) x = W.exits (src B) x;
  attached : forall x, ctx A x -> (bd A x = None <-> bd B x = None);
  bindings : forall x y a, occ_at A x a -> occ_at B y a ->
      (bd A x = None /\ bd B y = None) \/
      (exists i j, bd A x = Some i /\ bd B y = Some j /\ Sg.bisim (src A) (src B) i j)
}.

Lemma inside A i j : ctx A i -> In j (W.exits (src A) i) -> ctx A j.
Proof.
  intros [L N] J. split.
  - exact (Sg.closed_args (ok A) i j L J).
  - rewrite <- (same_part A i j L J). exact N.
Qed.
Lemma safe_leaf A x : ctx A x -> ht A x < ht A (hd A) -> bd A x = None.
Proof.
  intros [_ N] T. destruct (bd A x) as [v|] eqn:E; auto.
  pose proof (@boundary A x v E) as B. rewrite N in B. subst v.
  pose proof (proj2 (@through A x (hd A) E)). lia.
Qed.

(* This is the feedback exclusion step, for potentially different
   initially bisimilar context targets. Fullness transports unwiredness.
   No hypothesis here asserts that either initial context is acyclic. *)
Lemma cross_value A B (D:compatible A B) x y :
  ctx A x -> ctx B y -> Sg.bisim (src A) (src B) x y ->
  ht A x < ht A (hd A) -> val A x = val B y.
Proof.
  remember (ht A x) as n. revert x y Heqn.
  induction n using lt_wf_ind. intros x y E X Y Z Ht.
  destruct (Sg.bisim_step Z) as (L & R & V & M).
  assert (U: bd A x = None) by (apply safe_leaf; auto; lia).
  assert (P: bd B y = None).
  { apply Sg.keep_iff.
    assert (Q: bd B x = None) by (apply (proj1 (attached D X)); auto).
    assert (Q1: Sg.keep (bd B) x = true) by now apply Sg.keep_iff.
    rewrite <- Q1. symmetry. apply (proj1 (coh B)).
    - apply (proj1 (common D x)) in X. exact (proj1 X).
    - exact R.
    - unfold Sg.label in *. rewrite <- (proj1 (names_agree D X)). auto. }
  rewrite (local_value A x L U), (local_value B y R P).
  unfold Sg.label in V. rewrite V. f_equal. eapply all_read; [exact M|].
  intros i j I J F.
  pose proof (local_decrease A x i L U I) as LT.
  apply (H (ht A i)); eauto using inside; lia.
Qed.

(* Reachability requirement of a left pattern, expressed as strict
   decrease of the product's subtree height. A graph path suffices. *)
Inductive path (G:W.Drag) : nat -> nat -> Prop :=
| child : forall x y, Sg.live G x -> In y (W.exits G x) -> path G x y
| longer : forall x y z, Sg.live G x -> In y (W.exits G x) -> path G y z -> path G x z.
Lemma remains A x y :
  Sg.live (src A) x -> In y (W.exits (src A) x) -> bd A x = None.
Proof.
  intros L I. destruct (bd A x) as [z|] eqn:E; auto.
  destruct (@W.typed _ _ (proj1 (legal A)) x z E) as [_ [[a V] _]].
  change (In y (Sg.args (src A) x)) in I. rewrite (Sg.leaf (ok A) x L V) in I. contradiction.
Qed.
Lemma path_decreases A x y : path (src A) x y -> ht A y < ht A x.
Proof.
  induction 1.
  - eapply local_decrease; eauto using remains.
  - pose proof (local_decrease A x y H (remains A x y H H0) H0). lia.
Qed.

Lemma match_variable A B (D:compatible A B) x y a :
  occ_at A x a -> occ_at B y a -> path (src A) (hd A) x ->
  val A x = val B y.
Proof.
  intros X Y L. destruct (bindings D X Y) as [[P Q]|[i [j [P [Q F]]]]].
  - rewrite (local_value A x (proj1 X) P), (local_value B y (proj1 Y) Q).
    rewrite (proj2 (proj2 X)), (proj2 (proj2 Y)). auto.
  - rewrite (proj1 (@through A x i P)), (proj1 (@through B y j Q)).
    apply (cross_value D); auto.
    + split; [exact (proj2 (proj2 (@W.typed _ _ (proj1 (legal A)) x i P)))|].
      pose proof (@boundary A x i P) as C. now rewrite (proj1 (proj2 X)) in C.
    + split; [exact (proj2 (proj2 (@W.typed _ _ (proj1 (legal B)) y j Q)))|].
      pose proof (@boundary B y j Q) as C. now rewrite (proj1 (proj2 Y)) in C.
    + rewrite <- (proj2 (@through A x i P)). apply path_decreases; auto.
Qed.

Definition pat A x := Sg.live (src A) x /\ member A x = true.
Lemma at_head A : pat A (hd A).
Proof. split; [apply head_in|apply yes]. Qed.
Lemma below A x y : pat A x -> In y (W.exits (src A) x) -> pat A y.
Proof.
  intros [L N] I. split; [exact (Sg.closed_args (ok A) x y L I)|].
  rewrite <- (same_part A x y L I). auto.
Qed.

Record pattern (A:side) (p:tree) := {
  original : nat -> tree;
  source_value : original (hd A) = p;
  order_before : forall x, pat A x ->
    original x = roll (W.lbl (src A) x) (map original (W.exits (src A) x));
  covers : forall x, pat A x -> x = hd A \/ path (src A) (hd A) x
}.

Lemma list_var l x : In x (fvars (kids l)) <-> exists t, In t l /\ In x (vars t).
Proof.
  induction l as [|a l IH]; simpl.
  - firstorder.
  - rewrite in_app_iff,IH. split.
    + intros [P|[t [I T]]]; eauto.
    + intros [t [[<-|I] T]]; eauto.
Qed.

Lemma var_below A p (P:pattern A p) i j x :
  pat A i -> In j (W.exits (src A) i) -> In x (vars (original P j)) ->
    In x (vars (original P i)).
Proof.
  intros I J X. rewrite (order_before P I). destruct (W.lbl (src A) i) eqn:L.
  - simpl. apply list_var. exists (original P j); split; [apply in_map|]; auto.
  - pose proof (Sg.leaf (ok A) i (proj1 I) L) as E.
    unfold Sg.args in E. rewrite E in J. contradiction.
Qed.

Lemma var_at A p (P:pattern A p) x a :
  occ_at A x a -> In a (vars p).
Proof.
  intros [L [M X]].
  assert (F: forall i j, path (src A) i j -> pat A i ->
             In a (vars (original P j)) -> In a (vars (original P i))).
  { intros i j e. induction e; eauto using var_below,below. }
  assert (O:pat A x) by (now split).
  assert (V:In a (vars (original P x))).
  { rewrite (order_before P O),X; simpl; auto. }
  rewrite <- (source_value P). destruct (covers P O) as [->|E];
    eauto using at_head.
Qed.

Lemma var_seen A p (P:pattern A p) a :
  In a (vars p) -> exists x, occ_at A x a.
Proof.
  rewrite <- (source_value P).
  generalize (at_head A).
  generalize (hd A).
  intro i. remember (ht A i) as n. revert i Heqn.
  induction n using lt_wf_ind. intros i E I V.
  rewrite (order_before P I) in V. destruct (W.lbl (src A) i) eqn:L.
  - simpl in V. apply list_var in V. destruct V as [t [J K]].
    apply in_map_iff in J. destruct J as [j [<- J]].
    refine (H (ht A j) _ j eq_refl (@below A i j I J) K).
    rewrite E. exact (local_decrease A i j (proj1 I) (remains A i j (proj1 I) J) J).
  - simpl in V. destruct V as [<-|[]]. exists i. unfold occ_at; destruct I; auto.
Qed.

Definition is_occ A a i :=
  andb (member A i) (match W.lbl (src A) i with inl _ => false | inr b => Nat.eqb a b end).
Definition decode A (a:nat) :=
  match find (is_occ A a) (W.names (src A)) with
  | Some i => val A i
  | None => spr a
  end.
Lemma choose_label A i a : occ_at A i a -> decode A a = val A i.
Proof.
  intros [I [P E]]. unfold decode.
  destruct (find (is_occ A a) (W.names (src A))) as [j|] eqn:F.
  - apply find_some in F as [J X]. unfold is_occ in X.
    apply Bool.andb_true_iff in X as [_ X]. destruct (W.lbl (src A) j) eqn:L; [discriminate|].
    apply Nat.eqb_eq in X. subst. eapply label_resolved; eauto.
  - pose proof (find_none _ _ F i I) as N. unfold is_occ in N.
    rewrite P,E,Nat.eqb_refl in N. discriminate.
Qed.

Lemma eval_pattern A p (P:pattern A p) (u:subst)
  (F:forall x a, occ_at A x a -> u a = val A x) :
  val A (hd A) = inst u p.
Proof.
  rewrite <- (source_value P). generalize (at_head A). generalize (hd A).
  intros i. remember (ht A i) as n. revert i Heqn.
  induction n using lt_wf_ind. intros i E I.
  rewrite (order_before P I). destruct (W.lbl (src A) i) eqn:L.
  - assert (N: bd A i = None) by (apply (@W.internal_stays (src A) (bd A) i (W.typed (proj1 (legal A)))); exists n0; auto).
    rewrite (local_value A i (proj1 I) N), L. simpl. rewrite subst_kids,map_map.
    f_equal. f_equal. apply map_ext_in. intros j J.
    apply (H (ht A j)); [rewrite E; exact (local_decrease A i j (proj1 I) N J)|auto|eapply below;eauto].
  - simpl. symmetry. apply F. unfold occ_at. destruct I; auto.
Qed.

Theorem common_substitution A B (D:compatible A B) p q (P:pattern A p) (Q:pattern B q) :
  good_rule p q ->
  val A (hd A) = inst (decode A) p /\ val B (hd B) = inst (decode A) q.
Proof.
  intros [H G]. split.
  - exact (eval_pattern P (decode A) (@choose_label A)).
  - apply (eval_pattern Q). intros y a Y.
    destruct (var_seen P a (G a (var_at Q Y))) as [x X].
    rewrite (choose_label X). apply (match_variable D X Y).
    destruct X as [L [J K]]. assert (P1:pat A x) by (now split).
    destruct (covers P P1) as [->|T]; auto.
    rewrite <- (source_value P), (order_before P (at_head A)), K in H. exact (False_rect _ H).
Qed.

(* A finite tree is described by listing the vertices visited by the
   ordered traversal below each vertex. Absence of repeated visits
   enforces ordinary, unshared term endpoints. Root and parent uniqueness
   are given explicitly as in the definition of a term drag. *)
Definition live_out A := Sg.live (W.wired (src A) (bd A)).
Definition edge A i j :=
   live_out A i /\ In j (W.exits (W.wired (src A) (bd A)) i).
Record endpoint (A:side) (r:nat) (s:tree) := {
  tree_head : live_out A r;
  head_value : val A r = s;
  walk : nat -> list nat;
  visit : forall i, live_out A i -> walk i =
          i :: flat_map walk (W.exits (W.wired (src A) (bd A)) i);
  tree_all : forall i, live_out A i -> In i (walk r);
  linear : forall i, live_out A i -> NoDup (walk i);
  start : forall x, ~edge A x r;
  parent : forall x, live_out A x -> x <> r -> exists y, edge A y x;
  unique : forall x y z, edge A x z -> edge A y z -> x=y
}.
Definition res A := W.rho (src A) (bd A).
Lemma alive A x : live_out A x <-> Sg.live (src A) x /\ bd A x = None.
Proof. apply W.alive. Qed.
Lemma lift_edge A x y : Sg.live (src A) x -> In y (W.exits (src A) x) ->
     edge A x (res A y).
Proof.
  intros L I. split; [apply alive; eauto using remains|]. apply in_map; auto.
Qed.
Lemma unpack_edge A x y : edge A x y ->
  Sg.live (src A) x /\ exists z, In z (W.exits (src A) x) /\ res A z = y.
Proof.
  intros [L I]. apply alive in L. split; [tauto|]. apply in_map_iff in I.
  destruct I as [z [E J]]. eauto.
Qed.
Lemma res_id A i : bd A i=None -> res A i = i.
Proof. apply W.unchanged. Qed.
Lemma attached_to A x : ctx A x -> bd A x <> None -> res A x = res A (hd A).
Proof.
  intros [L M] N. destruct (bd A x) as [z|] eqn:E; [|contradiction].
  pose proof (@boundary A x z E) as F. rewrite M in F. subst.
  apply (@W.rho_step _ _ _ _ (proj1 (legal A)) E).
Qed.
Lemma cut_of_list {X:Type} (g:X->list nat) l v :
   NoDup (flat_map g l) -> In v (flat_map g l) ->
   exists a i b, l=a++i::b /\ In v (g i) /\
     ~In v (flat_map g a) /\ ~In v (flat_map g b).
Proof.
  assert (apart: forall p q:list nat, NoDup (p++q) -> In v p -> ~In v q).
  { induction p; simpl; [tauto|]. intros q D [E|I] J; inversion D; subst.
    - apply H1,in_app_iff; auto.
    - exact (IHp q H2 I J). }
  induction l as [|i l IH]; simpl; [tauto|]. intros D V.
  destruct (in_dec Nat.eq_dec v (g i)) as [I|N].
  - exists [],i,l. simpl. repeat split; auto. eapply apart; eauto.
  - apply in_app_iff in V. destruct V as [V|V]; [contradiction|].
    assert (tailN: forall a b:list nat, NoDup (a++b) -> NoDup b).
    { induction a; simpl; auto. intros b T. inversion T; eauto. }
    destruct (IH (tailN _ _ D) V) as (p & j & q & -> & J & L & R).
    exists (i::p),j,q. simpl. rewrite in_app_iff. tauto.
Qed.

Lemma kid_cat l k : kids (l++k) = cat (kids l) (kids k).
Proof. induction l; simpl; congruence. Qed.

Section Cut.
Context {A B:side} (D:compatible A B) {r s} (T:endpoint A r s)
        (keep:bd A (hd A)=None).
Definition trace_out i := walk T (res A i).
Definition hit i := In (hd A) (trace_out i).
Definition same i := val A i = val B i.
Definition paired_values i :=
    exists K, val A i = fill K (val A (hd A)) /\ val B i = fill K (val B (hd B)).
Definition compare_at i :=
  (~hit i -> same i) /\ (hit i -> paired_values i /\ ht B (hd B) <= ht B i /\
      (bd A i = None -> ht B (hd B) < ht B i)).
Lemma outside_equal l :
  (forall i, In i l -> compare_at i) ->
  ~In (hd A) (flat_map trace_out l) ->
  map (val A) l = map (val B) l.
Proof.
  intros H N. apply map_ext_in. intros x X. apply (proj1 (H x X)).
  intro E. apply N,in_flat_map. now exists x.
Qed.

Theorem compare_context i : ctx A i -> compare_at i.
Proof.
  remember (ht A i) as n. revert i Heqn.
  induction n using lt_wf_ind. intros i E I.
  pose proof (proj1 (common D i) I) as J.
  destruct (bd A i) eqn:F.
  - assert (U : res A i = res A (hd A)) by (apply attached_to; auto; congruence).
    assert (V : res B i = res B (hd B)).
    { apply attached_to; auto. intro Z. apply (proj2 (attached D I)) in Z. congruence. }
    assert (M: hit i).
    { unfold hit,trace_out. rewrite U, (res_id A _ keep).
      rewrite (visit T _ (proj2 (alive A _) (conj (head_in A) keep))). simpl; auto. }
    split; [tauto|]. intros _. split.
    + exists root. unfold val. change (value (photo A) (res A i) = value (photo A) (res A (hd A)) /\
         value (photo B) (res B i) = value (photo B) (res B (hd B))). now rewrite U,V.
    + split; [unfold ht,res in *; now rewrite V|congruence].
  - assert (J0:bd B i=None) by (apply (proj1 (attached D I)); auto).
    assert (C:forall y, In y (W.exits (src A) i) -> compare_at y).
    { intros y Y. apply (H (ht A y)); eauto using inside.
      rewrite E. exact (local_decrease A i y (proj1 I) F Y). }
    assert (R: trace_out i = i :: flat_map trace_out (W.exits (src A) i)).
    { unfold trace_out. rewrite (res_id A _ F).
      rewrite (visit T _ (proj2 (alive A _) (conj (proj1 I) F))).
      simpl. f_equal. generalize (W.exits (src A) i). intro l. induction l; simpl; auto.
      now rewrite IHl. }
    assert (N:NoDup (flat_map trace_out (W.exits (src A) i))).
    { assert (U:NoDup (trace_out i)).
      { unfold trace_out. rewrite (res_id A _ F). apply linear. apply alive; auto. exact (conj (proj1 I) F). }
      rewrite R in U. inversion U. auto. }
    destruct (names_agree D I) as [L M]. unfold Sg.label,Sg.args in *.
    pose proof (local_value A i (proj1 I) F) as VA.
    pose proof (local_value B i (proj1 J) J0) as VB.
    rewrite <- L, <- M in VB. split.
    + intros Z. unfold same. rewrite VA,VB. rewrite (outside_equal _ C); auto.
      unfold hit in Z. rewrite R in Z. simpl in Z; tauto.
    + unfold hit. rewrite R. intros [Z|Y].
      { subst i. destruct I as [_ U]. rewrite yes in U. discriminate. }
      destruct (cut_of_list trace_out _ _ N Y) as (l & x & k & X & Yx & Nl & Nk).
      assert (IH : In x (W.exits (src A) i)) by (rewrite X; apply in_app_iff; simpl; auto).
      destruct (proj2 (C x IH) Yx) as [[K [V1 V2]] [Lt _]].
      assert (O : ht B (hd B) < ht B i).
      { rewrite M in IH. pose proof (local_decrease B i x (proj1 J) J0 IH). lia. }
      split; [|lia].
      assert (Ll: map (val A) l = map (val B) l).
      { apply outside_equal; auto. intros v U. apply C. rewrite X. apply in_app_iff; auto. }
      assert (Lk: map (val A) k = map (val B) k).
      { apply outside_equal; auto. intros v U. apply C. rewrite X. apply in_app_iff. simpl; auto. }
      destruct (W.lbl (src A) i) as [a|a] eqn:Q.
      * exists (down a (kids (map (val B) l)) K (kids (map (val B) k))).
        rewrite VA,VB,X,!map_app. simpl. now rewrite !kid_cat, Ll,Lk,V1,V2.
      * pose proof (Sg.leaf (ok A) i (proj1 I) Q) as Z.
        unfold Sg.args in Z. rewrite Z in IH. contradiction.
Qed.
End Cut.

Lemma edge_lt A i j : edge A i j -> ht A j < ht A i.
Proof.
  intros E. destruct (unpack_edge E) as [L [z [I <-]]].
  assert (N:bd A (res A z)=None).
  { apply (proj2 (proj1 (alive A _) (@W.rho_in _ _ z (proj1 (legal A))
       (Sg.closed_args (ok A) i z L I)))). }
  unfold ht at 1. rewrite W.unchanged by auto.
  exact (local_decrease A i z L (remains A i z L I) I).
Qed.
Lemma endpoint_root A r s (T:endpoint A r s) z :
  live_out A z -> (forall i, ~edge A i z) -> z = r.
Proof.
  intros L E. destruct (Nat.eq_dec z r); auto.
  destruct (@parent A r s T z L n) as [i I]. exfalso; eapply E; eauto.
Qed.
Lemma from_pattern A p (P:pattern A p) x z :
  pat A x -> edge A x z -> ht A z < ht A (hd A).
Proof.
  intros J E. pose proof (edge_lt E).
  destruct (covers P J) as [->|R]; auto. pose proof (@path_decreases A _ _ R). lia.
Qed.

Lemma from_context A B (D:compatible A B) (N:bd A (hd A)=None) i j :
  ctx B i -> edge B i j ->
  (edge A i j /\ ctx B j) \/ (edge A i (hd A) /\ j = res B (hd B)).
Proof.
  intros C E. destruct (unpack_edge E) as [_ [z [I <-]]].
  apply (proj2 (common D i)) in C.
  rewrite <- (proj2 (names_agree D C)) in I.
  pose proof (@inside A i z C I) as Z. pose proof (lift_edge A i z (proj1 C) I) as K.
  destruct (bd A z) eqn:T.
  - assert (NA:bd A z<>None) by congruence. right.
    rewrite (attached_to Z NA), (res_id A _ N) in K. split; auto.
    apply attached_to; [apply (proj1 (common D z)); auto|].
    contradict NA. now apply (proj2 (attached D Z)).
  - rewrite (res_id A _ T) in K.
    rewrite (res_id B _ (proj1 (attached D Z) T)). left. split; auto. apply (proj1 (common D z)); auto.
Qed.
Lemma later_live A B (D:compatible A B) i :
  ctx A i -> live_out A i -> live_out B i.
Proof.
  intros C E. apply alive in E. apply alive. split.
  - exact (proj1 (proj1 (common D i) C)).
  - now apply (proj1 (attached D C)).
Qed.
Lemma path_last A i j :
  pat A i -> path (src A) i j -> exists x, pat A x /\ edge A x (res A j).
Proof.
  intros X M. induction M; eauto using lift_edge,below.
Qed.
Lemma internal_head A p (P:pattern A p) : internal p -> bd A (hd A)=None.
Proof.
  intro I. rewrite <- (source_value P), (order_before P (at_head A)) in I.
  destruct (W.lbl (src A) (hd A)) eqn:L; [|contradiction].
  apply (@W.internal_stays _ _ _ (W.typed (proj1 (legal A)))). now exists n.
Qed.
Lemma head_path A p (P:pattern A p) r s (T:endpoint A r s) :
  bd A (hd A)=None -> r <> hd A -> ctx A r.
Proof.
  intros N D. destruct (proj1 (alive A _) (tree_head T)) as [L _].
  split; auto. destruct (member A r) eqn:M; auto.
  destruct (covers P (conj L M : pat A r)) as [E|R]; [contradiction|].
  destruct (@path_last A _ _ (at_head A) R) as [i [_ F]].
  rewrite (res_id A _ (proj2 (proj1 (alive A _) (tree_head T)))) in F.
  exact (False_rect _ (start T F)).
Qed.

Section RecoverRoot.
Context {A B:side} (D:compatible A B) {p q:tree} (P:pattern A p) (Q:pattern B q)
     {r u:nat} {s t:tree} (T:endpoint A r s) (U:endpoint B u t)
     (N:bd A (hd A)=None).

Lemma proper_head :
  r <> hd A ->
  exists K, s = fill K (val A (hd A)) /\ t = fill K (val B (hd B)).
Proof.
  intro R. pose proof (head_path P T N R) as C.
  pose proof (compare_context D T N C) as Z.
  assert (M:hit T r).
  { unfold hit,trace_out. rewrite (res_id A _ (proj2 (proj1 (alive A _) (tree_head T)))).
    apply tree_all. apply alive. auto using head_in. }
  destruct (proj2 Z M) as [[K [L H]] [_ F]].
  specialize (F (proj2 (proj1 (alive A _) (tree_head T)))).
  assert (E:r=u).
  { apply (endpoint_root U); [eapply later_live; eauto using tree_head|].
    intros i I. pose proof (proj1 (proj1 (alive B _) (proj1 I))) as Li.
    destruct (member B i) eqn:J.
    - pose proof (from_pattern Q (conj Li J : pat B i) I). lia.
    - destruct (from_context D N (conj Li J : ctx B i) I) as [[Bad _]|[_ Eq]].
      + exact (start T Bad).
      + pose proof (proj2 (proj1 (alive B _) (later_live D C (tree_head T)))) as R0.
        unfold ht in F. rewrite (W.unchanged _ _ _ R0) in F.
        unfold res in Eq. rewrite Eq in F. lia. }
  exists K. rewrite <- (head_value T), <- (head_value U), <- E. auto.
Qed.
End RecoverRoot.

Section AtRoot.
Context {A B:side} (D:compatible A B) {p q:tree} (P:pattern A p) (Q:pattern B q)
     {u:nat} {s t:tree} (T:endpoint A (hd A) s) (U:endpoint B u t)
     (N:bd A (hd A)=None).

Lemma right_head :
  bd B (hd B)=None -> hd B = u.
Proof.
  intros K. apply (endpoint_root U).
  - apply alive. auto using head_in.
  - intros i I. pose proof (proj1 (proj1 (alive B _) (proj1 I))) as Li.
    destruct (member B i) eqn:J.
    + pose proof (from_pattern Q (conj Li J : pat B i) I). lia.
    + destruct (from_context D N (conj Li J : ctx B i) I) as [[Bad IsCtx]|[Bad _]].
      * destruct IsCtx as [_ K0]. rewrite yes in K0. discriminate.
      * exact (start T Bad).
Qed.

Lemma collapsed_head (G:good_rule p q) j :
  bd B (hd B)=Some j -> val B (hd B) = t.
Proof.
  intros E.
  destruct (@W.typed _ _ (proj1 (legal B)) _ _ E) as [Y [[a L] _]].
  assert (X:occ_at B (hd B) a) by (unfold occ_at; auto using yes).
  destruct (var_seen P a (proj2 G a (var_at Q X))) as [x X'].
  assert (Path:path (src A) (hd A) x).
  { destruct X' as [I [M V]].
    destruct (covers P (conj I M : pat A x)) as [->|R]; auto.
    rewrite <- (source_value P), (order_before P (at_head A)), V in G.
    exact (False_rect _ (proj1 G)). }
  destruct (bindings D X' X) as [[_ F]|[z [y [Z _]]]]; [congruence|].
  pose proof (@boundary A x z Z) as M. rewrite (proj1 (proj2 X')) in M.
  assert (C:ctx A z).
  { split; [exact (proj2 (proj2 (@W.typed _ _ (proj1 (legal A)) x z Z)))|auto]. }
  assert (F:bd A z=None).
  { apply safe_leaf; auto. rewrite <- (proj2 (@through A x z Z)).
    exact (path_decreases A Path). }
  destruct (@path_last A _ _ (at_head A) Path) as [i [Pi Ii]].
  unfold res in Ii. rewrite (@W.rho_step _ _ x z (proj1 (legal A)) Z),
    (W.unchanged _ _ _ F) in Ii.
  assert (R:z=u).
  { apply (endpoint_root U).
    - apply (later_live D C). apply alive. split; [exact (proj1 C)|auto].
    - intros k I. pose proof (proj1 (proj1 (alive B _) (proj1 I))) as Li.
      destruct (member B k) eqn:J.
      + destruct (covers Q (conj Li J : pat B k)) as [->|Dk].
        * pose proof (proj2 (proj1 (alive B _) (proj1 I))). congruence.
        * inversion Dk; subst; pose proof (Sg.leaf (ok B) (hd B) Y L) as K;
            unfold Sg.args in K; rewrite K in *; contradiction.
      + destruct (from_context D N (conj Li J : ctx B k) I) as [[Bad IsCtx]|[Bad _]].
        * pose proof (@unique A _ _ T i k z Ii Bad) as Pk. subst k.
          pose proof (proj2 (proj2 (common D i) (conj Li J))). destruct Pi; congruence.
        * exact (start T Bad). }
  rewrite <- (match_variable D X' X Path), (proj1 (@through A x z Z)).
  assert (Val:val A z=val B z).
  { apply (cross_value D C (proj1 (common D z) C)).
    - (* Corresponding vertices of the common context have the same value. *)
      exists (fun a b => a=b /\ ctx A a). split; [|auto].
      intros m n0 [<- M0]. destruct (names_agree D M0) as [Mn Me].
      split; [exact (proj1 M0)|]. split; [exact (proj1 (proj1 (common D m) M0))|].
      split; [auto|]. unfold Sg.args; rewrite <-Me. apply Sg.all_diagonal. eauto using inside.
    - rewrite <- (proj2 (@through A x z Z)). exact (path_decreases A Path). }
  now rewrite Val,R, (head_value U).
Qed.
End AtRoot.


Lemma preserves_rule d l r : good_rule l r -> good_rule (inst d l) (inst d r).
Proof.
  intros [H G]. split.
  - destruct l; simpl in *; tauto.
  - intros x X. apply var_image in X as [y [Y I]]. apply var_image. eauto.
Qed.

(* These are graph hypotheses, not assumptions about the decoded term
   context or substitution. In particular the boards may contain feedback.
   The theorem applies to any common instance, including any variant of a
   schema instance. Such a variant is subsumed by composition of substitutions. *)
Theorem lemma94_graph A B (D:compatible A B) d l r
    (P:pattern A (inst d l)) (Q:pattern B (inst d r)) a b s t
    (T:endpoint A a s) (U:endpoint B b t) :
    good_rule l r -> term_step l r s t.
Proof.
  intros H. pose proof (preserves_rule d H) as G.
  pose proof (internal_head P (proj1 G)) as N.
  assert (K0:exists K, s=fill K (val A (hd A)) /\ t=fill K (val B (hd B))).
  { destruct (Nat.eq_dec a (hd A)) as [E|E].
    - subst a. exists root; simpl. split; [now rewrite (head_value T)|].
      destruct (bd B (hd B)) as [j|] eqn:K.
      + symmetry. exact (collapsed_head D P Q T U N G K).
      + rewrite (right_head D Q T U N K). now rewrite (head_value U).
    - exact (proper_head D P Q T U N E). }
  destruct K0 as [K [X Y]]. destruct (common_substitution D P Q G) as [E F].
  rewrite E,(proj1 (comp _ _)) in X. rewrite F,(proj1 (comp _ _)) in Y.
  unfold term_step. eauto.
Qed.

End TermDrag.
