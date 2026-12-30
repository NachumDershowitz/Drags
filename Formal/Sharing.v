(* Pointed bisimilarity, sharing and coherent wiring for finite cyclic graphs.
   Vertex and label identifiers are natural numbers. An ordered list of
   successors records argument indices including repeated successors. *)
From Coq Require Import List Arith Bool Lia PeanoNat.
Import ListNotations.
Set Implicit Arguments.

Require Wiring.
Definition graph := Wiring.Drag.
Notation Graph := Wiring.mkDrag.
Definition verts := Wiring.names.
Definition label := Wiring.lbl.
Definition args := Wiring.exits.
Definition roots := Wiring.roots.
Definition live (G:graph) x := In x (verts G).
Record graph_ok (G:graph) : Prop := {
  once : NoDup (verts G);
  closed_args : forall x y, live G x -> In y (args G x) -> live G y;
  leaf : forall x a, live G x -> label G x = inr a -> args G x = []
}.
Definition relation := nat -> nat -> Prop.
Definition simulation (G H:graph) (R:relation) :=
  forall x y, R x y -> live G x /\ live H y /\ label G x = label H y /\
                        Forall2 R (args G x) (args H y).
Definition bisim (G H:graph) x y :=
  exists R:relation, simulation G H R /\ R x y.
Definition equal_values (G H:graph) :=
  (forall x, live G x -> exists y, bisim G H x y) /\
  (forall y, live H y -> exists x, bisim G H x y).
Definition weight (l:list nat) (f:nat -> nat) := Wiring.vsum l f.
Definition mass (G:graph) (p:nat -> bool) :=
  weight (verts G) (fun x => if p x then roots G x else 0).
Definition agree (G H:graph) (p q:nat -> bool) :=
  forall x y, bisim G H x y -> p x = q y.
Definition sharing (G H:graph) :=
  equal_values G H /\ forall p q, agree G H p q -> mass G p = mass H q.

Lemma all_mono (R S:relation) l k :
  (forall x y, R x y -> S x y) ->
  Forall2 R l k -> Forall2 S l k.
Proof. intros H HR. induction HR; constructor; auto. Qed.
Lemma all_flip (R:relation) l k :
  Forall2 R l k -> Forall2 (fun y x => R x y) k l.
Proof. induction 1; constructor; auto. Qed.
Lemma all_chain (R S:relation) l k m :
  Forall2 R l k -> Forall2 S k m ->
  Forall2 (fun x z => exists y, R x y /\ S y z) l m.
Proof.
  intros A. revert m. induction A; intros m B; inversion B; subst;
    constructor; eauto.
Qed.
Lemma all_map (R S:relation) f g l k :
  (forall x y, R x y -> S (f x) (g y)) ->
  Forall2 R l k -> Forall2 S (map f l) (map g k).
Proof. intros H HR. induction HR; simpl; constructor; eauto. Qed.
Lemma all_diagonal (R:relation) l :
  (forall x, In x l -> R x x) -> Forall2 R l l.
Proof.
  induction l; intros H; constructor; simpl in *; auto.
Qed.

Lemma bisim_step G H : simulation G H (bisim G H).
Proof.
  intros x y [R [s r]].
  destruct (s x y r) as (lx & ly & e & a).
  repeat split; try assumption. eapply all_mono; [|exact a].
  intros p q b. exists R. auto.
Qed.

Lemma bisim_refl G (g:graph_ok G) x : live G x -> bisim G G x x.
Proof.
  intro L. exists (fun a b => live G a /\ a=b). split; [|auto].
  intros a b [A ->]. repeat split; auto. apply all_diagonal.
  intros y I. split; auto. eapply closed_args; eauto.
Qed.
Lemma bisim_sym G H x y : bisim G H x y -> bisim H G y x.
Proof.
  intro B. exists (fun b a => bisim G H a b). split; [|exact B].
  intros b a e. destruct (bisim_step e) as (i & j & k & h).
  repeat split; auto. apply all_flip. exact h.
Qed.
Lemma bisim_trans G H K x y z :
  bisim G H x y -> bisim H K y z -> bisim G K x z.
Proof.
  intros B C. exists (fun a c => exists b, bisim G H a b /\ bisim H K b c).
  split; [|eauto]. intros a c (b & D & E).
  destruct (bisim_step D) as (i & j & k & h).
  destruct (bisim_step E) as (_ & m & n & o).
  repeat split; auto. congruence. eapply all_chain; eauto.
Qed.
Lemma sprouts_match G H (g:graph_ok G) (h:graph_ok H) x y a :
  live G x -> live H y -> label G x = inr a -> label H y = inr a ->
  bisim G H x y.
Proof.
  intros lx ly L K. exists (fun u v => u=x /\ v=y). split; [|auto].
  intros u v [-> ->]. repeat split; auto. congruence.
  rewrite (leaf g _ lx L), (leaf h _ ly K). constructor.
Qed.


Definition board := Wiring.Board.
Definition keep := Wiring.keep.
Definition resolve := Wiring.rho.
Definition output := Wiring.wired.
Definition charge := Wiring.load.
Definition edge_heads := Wiring.heads.
Definition full G W :=
  forall x y, live G x -> live G y -> label G x = label G y ->
              keep W x = keep W y.
Definition pointed G H W U :=
  forall x y, live G x -> live H y -> label G x = label H y ->
              keep W x = false -> keep U y = false ->
              bisim (output G W) (output H U) (resolve G W x) (resolve H U y).
Definition coherent G W := full G W /\ pointed G G W W.
Definition bound G W a := exists x, live G x /\ label G x = a /\ keep W x = false.
Definition same_labels G H W U := forall a, bound G W a <-> bound H U a.
Definition matches G H (W U:board) :=
  forall x t, live G x -> W x = Some t ->
    exists y u, live H y /\ label G x = label H y /\
      U y = Some u /\ bisim G H t u.

Lemma keep_iff W x : keep W x = true <-> W x = None.
Proof. apply Wiring.kept. Qed.
Lemma output_live G W x :
  live (output G W) x <-> live G x /\ keep W x = true.
Proof. apply filter_In. Qed.
Lemma resolve_id G W x :
  keep W x = true -> resolve G W x = x.
Proof. intro H. apply Wiring.unchanged. apply keep_iff; auto. Qed.
Lemma output_ok G W (g:graph_ok G) (w:Wiring.valid G W) :
  graph_ok (output G W).
Proof.
  constructor.
  - apply NoDup_filter, once; auto.
  - intros x y hx hy. apply output_live in hx. apply in_map_iff in hy.
    destruct hy as (z & <- & hz). apply Wiring.rho_in; [exact (proj1 w)|].
    eapply closed_args; eauto. exact (proj1 hx).
  - intros x a hx e. apply output_live in hx.
    change (map (resolve G W) (args G x) = []).
    rewrite (leaf g x (proj1 hx) e); auto.
Qed.

Lemma keep_agrees G H W U (f:full G W) (h:full H U)
      (m:same_labels G H W U) x y :
  live G x -> live H y -> label G x = label H y ->
  keep W x = keep U y.
Proof.
  intros l k e. destruct (keep W x) eqn:F, (keep U y) eqn:T; auto.
  - assert (b:bound H U (label G x)) by (exists y; auto).
    apply m in b. destruct b as (z & a & i & j).
    pose proof (f z x a l i). congruence.
  - assert (b:bound G W (label H y)) by (exists x; auto).
    apply m in b. destruct b as (z & a & i & j).
    pose proof (h z y a k i). congruence.
Qed.


Definition preserve G H W U :=
  forall x y, bisim G H x y ->
    bisim (output G W) (output H U) (resolve G W x) (resolve H U y).

(* Lemma 47, including the comparison on different inputs. *)
Theorem pointed_lift G H W U (f:full G W) (h:full H U)
  (m:same_labels G H W U) (p:pointed G H W U) :
  preserve G H W U.
Proof.
  intros x y e.
  set (T := fun a b =>
    bisim (output G W) (output H U) a b \/
    exists s t, bisim G H s t /\ resolve G W s = a /\ resolve H U t = b).
  exists T. split; [| right; eauto].
  assert (step: forall a b, bisim (output G W) (output H U) a b ->
     live (output G W) a /\ live (output H U) b /\
     label (output G W) a = label (output H U) b /\
     Forall2 T (args (output G W) a) (args (output H U) b)).
  { intros a b E. destruct (bisim_step E) as (lx & ly & L & A).
    repeat split; auto. eapply all_mono; [|exact A]. intros. now left. }
  intros a b [E|(s & t & B & <- & <-)]; [auto|].
  destruct (bisim_step B) as (ls & lt & l & A).
  pose proof (keep_agrees f h m s t ls lt l) as K.
  destruct (keep W s) eqn:Ks; [|apply step; apply p; auto].
  symmetry in K. rewrite (resolve_id G W s Ks), (resolve_id H U t K).
  repeat split; try (apply output_live; auto).
  - exact l.
  - eapply all_map; [|exact A]. intros i j H0. right. eauto.
Qed.

Theorem Lemma47_coherent G W (c:coherent G W) : preserve G G W W.
Proof. apply pointed_lift; [exact (proj1 c)|exact (proj1 c)|intro; tauto|exact (proj2 c)]. Qed.
Theorem Lemma47_pointwise G W U (g:graph_ok G) (c:coherent G W)
        (d:coherent G U) (m:same_labels G G W U) (p:pointed G G W U) :
  forall x, live G x ->
  bisim (output G W) (output G U) (resolve G W x) (resolve G U x).
Proof.
  intros x L. apply (pointed_lift (proj1 c) (proj1 d) m p).
  apply bisim_refl; auto.
Qed.


Section Matching.
Context {G H:graph} {W U:board}.
Hypotheses (g:graph_ok G) (h:graph_ok H)
           (w:Wiring.valid G W) (u:Wiring.valid H U)
           (c:coherent G W) (d:coherent H U)
           (m:same_labels G H W U) (M:matches G H W U).

(* Shorten the chosen chain in G. There is no synchrony assumption
   on representative chains in H. *)
Definition transported x y :=
  exists t, bisim G H x t /\
    bisim (output H U) (output H U) (resolve H U t) (resolve H U y).
Lemma transport_edge x t y :
  W x = Some t -> bisim G H x y -> transported t y.
Proof.
  intros eq B. destruct (bisim_step B) as (lx & ly & l & _).
  destruct (M lx eq) as (v & a & hv & E & T & D).
  exists a. split; [exact D|].
  destruct (Wiring.typed (proj1 w) _ eq) as (_ & [n N] & _).
  assert (V:bisim H H v y).
  { apply (sprouts_match h h v y (a:=n)); auto; unfold label in *; congruence. }
  unfold resolve. rewrite <- (Wiring.rho_step v (proj1 u) T).
  apply Lemma47_coherent; auto.
Qed.
Lemma transport_long x t :
  Wiring.reaches W x t -> forall y, bisim G H x y -> transported t y.
Proof.
  intro e. induction e; intros a B.
  - eapply transport_edge; eauto.
  - destruct (transport_edge H0 B) as (v & e1 & e2).
    destruct (IHe v e1) as (v' & e3 & e4).
    exists v'. split; auto. eapply bisim_trans; eauto.
Qed.
Lemma transport_all x y :
  bisim G H x y -> transported (resolve G W x) y.
Proof.
  intro B. destruct (Wiring.resolves G W x) as [E|e].
  - unfold resolve. rewrite <- E. exists y. split; auto.
    apply bisim_refl; [apply output_ok; auto|].
    apply Wiring.rho_in; [exact (proj1 u)|].
    exact (proj1 (proj2 (bisim_step B))).
  - apply (transport_long e B).
Qed.


Definition linked a b :=
  live (output G W) a /\ exists y, bisim G H a y /\
    bisim (output H U) (output H U) (resolve H U y) b.

Lemma link_initial x y : bisim G H x y ->
    linked (resolve G W x) (resolve H U y).
Proof.
  intro B. split.
  - apply Wiring.rho_in; [exact (proj1 w)|exact (proj1 (bisim_step B))].
  - apply transport_all; auto.
Qed.
Lemma links_simulate : simulation (output G W) (output H U) linked.
Proof.
  intros a b [la (y & e & t)].
  destruct (bisim_step e) as (la' & ly & L & A).
  pose proof (keep_agrees (proj1 c) (proj1 d) m a y la' ly L) as K.
  rewrite (proj2 (proj1 (output_live _ _ _) la)) in K. symmetry in K.
  rewrite (resolve_id H U y K) in t.
  destruct (bisim_step t) as (_ & lb & E & B).
  split; [exact la|]. split; [exact lb|]. split.
  - transitivity (label H y); [exact L|exact E].
  - assert (D:Forall2 linked (args (output G W) a) (args (output H U) y)).
    { eapply all_map; [apply link_initial|exact A]. }
    eapply all_mono; [|exact (all_chain D B)].
    intros i j (v & [li (z & A' & H')] & E'). split; auto.
    exists z. split; auto. eapply bisim_trans; eauto.
Qed.

Theorem matching_lift : preserve G H W U.
Proof.
  intros x y B. exists linked. split; [apply links_simulate|].
  apply link_initial; auto.
Qed.
End Matching.

Theorem Lemma49_values G H W U (g:graph_ok G) (h:graph_ok H)
      (w:Wiring.valid G W) (u:Wiring.valid H U)
      (c:coherent G W) (d:coherent H U) (m:same_labels G H W U)
      (ev:equal_values G H) (choice:pointed G H W U \/ matches G H W U) :
  preserve G H W U /\ equal_values (output G W) (output H U).
Proof.
  assert (p:preserve G H W U).
  { destruct choice as [P|M].
    - exact (pointed_lift (proj1 c) (proj1 d) m P).
    - apply matching_lift; auto. }
  split; auto. destruct ev as [s t]. split.
  - intros x L. apply output_live in L.
    destruct (s x (proj1 L)) as [y B].
    specialize (p x y B). rewrite (resolve_id G W x (proj2 L)) in p. eauto.
  - intros y L. apply output_live in L.
    destruct (t y (proj1 L)) as [x B].
    specialize (p x y B). rewrite (resolve_id H U y (proj2 L)) in p. eauto.
Qed.


Lemma wf_from_signature a G : Wiring.Good a G -> graph_ok G.
Proof.
  intro A. constructor.
  - apply (Wiring.unique A).
  - exact (Wiring.closed A).
  - intros x b L T. pose proof (Wiring.shape A x L) as e.
    unfold label in T. rewrite T in e. now apply length_zero_iff_nil.
Qed.

(* Charge is counted by indexed incoming edges, not by the root count
   of the origins. The expression below is the aggregate over a set of
   final pointed classes, given by a Boolean observation on vertices. *)
Definition debits G W (p:nat -> bool) :=
  Wiring.vsum (verts G) (fun x =>
    if (negb (keep W x) && p (resolve G W x))%bool then Wiring.pred G x else 0).
Lemma vsum_add l f g :
  Wiring.vsum l (fun x => f x + g x) = Wiring.vsum l f + Wiring.vsum l g.
Proof. induction l; simpl; lia. Qed.
Lemma vsum_swap l k f :
  Wiring.vsum l (fun x => Wiring.vsum k (f x)) =
  Wiring.vsum k (fun y => Wiring.vsum l (fun x => f x y)).
Proof.
  induction l as [|z l IH].
  - simpl. symmetry. apply Wiring.vsum_zero.
  - simpl. rewrite vsum_add. congruence.
Qed.
Lemma vsum_indicator l y (p:nat -> bool) z :
  NoDup l -> In y l ->
  Wiring.vsum l (fun x => if (p x && Nat.eqb y x)%bool then z else 0)
  = if p y then z else 0.
Proof.
  intro D. induction D as [|x l n d IH]; simpl; [tauto|].
  intros [E|L].
  - subst x. rewrite Nat.eqb_refl, Bool.andb_true_r.
    rewrite <- (Nat.add_0_r (if p y then z else 0)) at 2.
    f_equal. rewrite <- (Wiring.vsum_zero l). apply Wiring.vsum_ext.
    intros t h. assert (y<>t) by congruence. rewrite (proj2 (Nat.eqb_neq y t) H), Bool.andb_false_r. apply Wiring.vsum_zero.
  - assert (y<>x) by congruence. rewrite (proj2 (Nat.eqb_neq y x) H), Bool.andb_false_r.
    simpl. auto.
Qed.


Lemma debit_sum a G W (g:Wiring.Good a G) (w:Wiring.valid G W)
      (p:nat -> bool) :
  Wiring.vsum (verts (output G W)) (fun x => if p x then charge G W x else 0)
  = debits G W p.
Proof.
  set (cost := fun x y => if p x && (resolve G W y =? x) then
                    (if keep W y then 0 else Wiring.pred G y) else 0).
  transitivity (Wiring.vsum (verts (output G W))
                 (fun x => Wiring.vsum (verts G) (cost x))).
  - apply Wiring.vsum_ext. intros x X.
    pose proof (proj2 (proj1 (Wiring.alive G W x) X)) as N.
    unfold charge. rewrite (Wiring.charge_survivor x g (proj1 w) N).
    unfold cost. destruct (p x).
    + unfold Wiring.Q. apply Wiring.vsum_ext. intros y _.
      unfold resolve,keep. destruct (Wiring.keep W y), (Wiring.rho G W y =? x); auto.
    + symmetry. apply Wiring.vsum_zero.
  - rewrite vsum_swap. unfold debits. apply Wiring.vsum_ext.
    intros y Y. unfold cost. rewrite vsum_indicator.
    + destruct (keep W y), (p (resolve G W y)); auto.
    + exact (once (output_ok (wf_from_signature g) w)).
    + exact (Wiring.rho_in y (proj1 w) Y).
Qed.
Lemma vsum_filter l (k:nat -> bool) f :
  Wiring.vsum (filter k l) f =
  Wiring.vsum l (fun x => if k x then f x else 0).
Proof. induction l as [|x l IH]; simpl; auto. destruct (k x); simpl; congruence. Qed.

Theorem charge_balance a G W (g:Wiring.Good a G) (w:Wiring.valid G W) p :
  mass (output G W) p + debits G W p = mass G (fun x => keep W x && p x).
Proof.
  rewrite <- (debit_sum g w). unfold mass,weight.
  rewrite <- vsum_add.
  transitivity (Wiring.vsum (filter (keep W) (verts G))
     (fun x => if p x then roots G x else 0)).
  - apply Wiring.vsum_ext. intros x _. destruct (p x); [|auto].
    change (roots G x - charge G W x + charge G W x = roots G x).
    apply Nat.sub_add. exact ((proj2 w) x).
  - rewrite vsum_filter. apply Wiring.vsum_ext. intros x _.
    destruct (keep W x); auto.
Qed.


Definition same_charges G H W U :=
  forall p q, agree (output G W) (output H U) p q ->
    debits G W p = debits H U q.

Theorem Lemma49_sharing a G H W U (g:Wiring.Good a G) (h:Wiring.Good a H)
      (w:Wiring.valid G W) (u:Wiring.valid H U)
      (c:coherent G W) (d:coherent H U) (m:same_labels G H W U)
      (sh:sharing G H) (choice:pointed G H W U \/ matches G H W U)
      (eq:same_charges G H W U) : sharing (output G W) (output H U).
Proof.
  destruct sh as [ev roots_eq].
  destruct (Lemma49_values (wf_from_signature g) (wf_from_signature h)
      w u c d m ev choice) as [P V].
  split; [assumption|]. intros p q E.
  apply (Nat.add_cancel_r _ _ (debits G W p)).
  rewrite (charge_balance g w), (eq _ _ E), (charge_balance h u).
  apply roots_eq. intros x y B.
  destruct (bisim_step B) as (X & Y & L & _).
  pose proof (keep_agrees (proj1 c) (proj1 d) m x y X Y L) as K.
  destruct (keep W x) eqn:Xk; rewrite <- K; [|auto].
  symmetry in K. specialize (P x y B).
  rewrite (resolve_id G W x Xk), (resolve_id H U y K) in P.
  simpl. now apply E.
Qed.

Lemma sharing_refl G (g:graph_ok G) : sharing G G.
Proof.
  split.
  - split; intros x X; exists x; apply bisim_refl; auto.
  - intros p q e. unfold mass,weight. apply Wiring.vsum_ext.
    intros x X. now rewrite (e x x (bisim_refl g x X)).
Qed.
Lemma common_charge G W U (g:graph_ok G)
      (K:forall x, live G x -> keep W x = keep U x)
      (P:preserve G G W U) : same_charges G G W U.
Proof.
  intros p q E. apply Wiring.vsum_ext.
  intros x X. rewrite (K x X), (E _ _ (P x x (bisim_refl g x X))).
  reflexivity.
Qed.

Theorem sharing_same_board_input a G W U (g:Wiring.Good a G)
      (w:Wiring.valid G W) (u:Wiring.valid G U)
      (c:coherent G W) (d:coherent G U)
      (K:forall x, live G x -> keep W x = keep U x)
      (choice:pointed G G W U \/ matches G G W U) :
      sharing (output G W) (output G U).
Proof.
  assert (m:same_labels G G W U).
  { intro t. split; intros (x & L & A & B); exists x; repeat split;
       auto; specialize (K x L); congruence. }
  pose proof (wf_from_signature g) as g'.
  pose proof (sharing_refl g') as sh.
  apply (Lemma49_sharing g g w u c d m sh choice).
  apply common_charge; auto.
  exact (proj1 (Lemma49_values g' g' w u c d m (proj1 sh) choice)).
Qed.


(* A common context as in Definition 73, after transport by its
   equimorphism. The agreement required below is on whole alternatives
   (including absence of an attachment). *)
Definition component C G :=
  forall x, live C x -> live G x /\ label C x = label G x /\ args C x = args G x.
Definition juxtaposition R C G :=
  component R G /\ component C G /\
  (forall x, live G x -> live R x \/ live C x).
Definition extends_choice C (l r:option nat) : Prop :=
  match l,r with
  | None,None => True
  | Some x,Some y => bisim C C x y
  | _,_ => False
  end.
Definition compatible_right L R C (B V:board) (eta:nat->nat) :=
  (forall x y a, live L x -> live R y -> label L x = inr a ->
                      label R y = inr a -> extends_choice C (B x) (V y)) /\
  (forall x, live C x -> V x = option_map eta (B x)).
Definition no_new_variables L R :=
  forall y a, live R y -> label R y = inr a ->
              exists x, live L x /\ label L x = inr a.

Lemma component_bisim C G (incl:component C G) x y :
  bisim C C x y -> bisim G G x y.
Proof.
  intro B. exists (bisim C C). split; auto.
  intros u v E. destruct (bisim_step E) as (A & D & L & R).
  destruct (incl u A) as (F & I & J).
  destruct (incl v D) as (F' & I' & J').
  rewrite <- I, <- I', <- J, <- J'. auto.
Qed.

Lemma right_choice L R C G (B W U:board) eta
    (parts:juxtaposition R C G) (nv:no_new_variables L R)
    (p:compatible_right L R C B W eta)
    (q:compatible_right L R C B U eta)
    (g:graph_ok G) (w:Wiring.valid G W) x t
    (X:live G x) (T:W x=Some t) :
    exists v, U x=Some v /\ bisim G G t v.
Proof.
  destruct (Wiring.typed (proj1 w) x T) as (_ & [a A] & Y).
  destruct parts as (GR & GC & cases).
  destruct p as [pw cw], q as [pu cu].
  destruct (cases x X) as [r|c].
  - assert (Rlab:label R x = inr a).
    { rewrite (proj1 (proj2 (GR _ r))). exact A. }
    destruct (nv x a r Rlab) as (s & Ls & Llab).
    specialize (pw s x a Ls r Llab Rlab).
    specialize (pu s x a Ls r Llab Rlab).
    rewrite T in pw.
    destruct (B s) as [j|]; [|contradiction].
    destruct (U x) as [v|]; [|contradiction].
    exists v. split; auto. apply (component_bisim GC).
    eapply bisim_trans; [apply bisim_sym; exact pw|exact pu].
  - exists t. split; [rewrite (cu _ c), <- (cw _ c); auto|].
    apply bisim_refl; auto.
Qed.

Theorem Theorem84 a L R C G (B W U:board) eta
    (parts:juxtaposition R C G) (nv:no_new_variables L R)
    (p:compatible_right L R C B W eta)
    (q:compatible_right L R C B U eta)
    (g:Wiring.Good a G) (w:Wiring.valid G W) (u:Wiring.valid G U)
    (c:coherent G W) (d:coherent G U) :
    sharing (output G W) (output G U).
Proof.
  pose proof (wf_from_signature g) as g'.
  apply (sharing_same_board_input g w u c d).
  - intros x X. unfold keep,Wiring.keep.
    destruct (W x) as [s|] eqn:E, (U x) as [t|] eqn:F; auto.
    + destruct (right_choice parts nv p q g' w x X E) as (v & A & _). congruence.
    + destruct (right_choice parts nv q p g' u x X F) as (v & A & _). congruence.
  - right. intros x t X T.
    destruct (right_choice parts nv p q g' w x X T) as (v & A & D).
    exists x, v. repeat split; auto.
Qed.


(* Deciding the greatest bisimulation by removing incompatible pairs
   from the finite Cartesian product. Each nonfinal sweep removes a pair. *)
Definition pairs := list (nat * nat).
Definition related (l:pairs) (x y:nat) := In (x,y) l.
Definition pair_eq (x y:nat * nat) : {x=y}+{x<>y}.
Proof. decide equality; apply Nat.eq_dec. Defined.
Definition tag_eq (x y:nat + nat) : {x=y}+{x<>y}.
Proof. decide equality; apply Nat.eq_dec. Defined.
Definition in_pairs (l:pairs) x y :=
  if in_dec pair_eq (x,y) l then true else false.
Lemma in_pairs_spec l x y : in_pairs l x y = true <-> related l x y.
Proof. unfold in_pairs,related. destruct (in_dec _ _ _); intuition discriminate. Qed.
Fixpoint args_match (l:pairs) (u v:list nat) :=
  match u,v with
  | [],[] => true
  | x::xs,y::ys => in_pairs l x y && args_match l xs ys
  | _,_ => false
  end.
Lemma args_match_spec l u v :
   args_match l u v = true <-> Forall2 (related l) u v.
Proof.
  revert v. induction u as [|x u IH]; intros [|y v]; simpl.
  - split; auto.
  - split; intro H; inversion H.
  - split; intro H; inversion H.
  - rewrite andb_true_iff, in_pairs_spec, IH.
    split; [intros [A B]; constructor; auto|intros A; inversion A; auto].
Qed.
Definition fits G H l (p:nat * nat) :=
  if tag_eq (label G (fst p)) (label H (snd p))
  then args_match l (args G (fst p)) (args H (snd p))
  else false.
Definition prune G H l := filter (fits G H l) l.
Lemma prune_spec G H l x y : related (prune G H l) x y <->
  related l x y /\ label G x=label H y /\ Forall2 (related l) (args G x) (args H y).
Proof.
  unfold related,prune. rewrite filter_In. unfold fits. simpl.
  destruct (tag_eq (label G x) (label H y)).
  - rewrite args_match_spec. unfold related. tauto.
  - intuition discriminate.
Qed.
Fixpoint refine G H n l : pairs :=
  match n with
  | 0 => l
  | S k => let l' := prune G H l in
           if length l' =? length l then l else refine G H k l'
  end.
Lemma filter_equal {A} (p:A->bool) l :
  length (filter p l) = length l -> filter p l = l.
Proof.
  induction l as [|x l IH]; auto. simpl. destruct (p x); simpl.
  - intro H. f_equal. apply IH; lia.
  - pose proof (filter_length_le p l). lia.
Qed.
Definition typed_pairs G H l :=
  forall x y, related l x y -> live G x /\ live H y.

Lemma refine_sound G H n l :
  typed_pairs G H l -> length l <= n ->
  simulation G H (related (refine G H n l)).
Proof.
  revert l. induction n; intros l T L.
  - destruct l; simpl in *; [intros x y F; inversion F|lia].
  - simpl. destruct (length (prune G H l) =? length l) eqn:E.
    + apply Nat.eqb_eq in E. apply filter_equal in E.
      intros x y e. pose proof (T _ _ e) as [lx ly].
      assert (a:related (prune G H l) x y) by (unfold prune; now rewrite E).
      apply prune_spec in a. tauto.
    + apply IHn.
      * intros x y A. apply prune_spec in A. apply T; tauto.
      * apply Nat.eqb_neq in E. pose proof (filter_length_le (fits G H l) l).
        unfold prune in *. lia.
Qed.
Lemma refine_complete G H n l :
  (forall x y, bisim G H x y -> related l x y) ->
  forall x y, bisim G H x y -> related (refine G H n l) x y.
Proof.
  revert l. induction n; intros l A; simpl; [auto|].
  destruct (length (prune G H l) =? length l); [auto|].
  apply IHn. intros x y B. apply prune_spec.
  destruct (bisim_step B) as (_ & _ & L & M). split; auto.
  split; auto. eapply all_mono; eauto.
Qed.

Definition compare_vertices G H :=
  let l := list_prod (verts G) (verts H) in
  in_pairs (refine G H (length l) l).

Theorem compare_spec G H x y :
  compare_vertices G H x y = true <-> bisim G H x y.
Proof.
  unfold compare_vertices. rewrite in_pairs_spec. split.
  - intro h. eexists. split; [|exact h].
    apply refine_sound; [|auto]. intros i j B. apply in_prod_iff. exact B.
  - apply refine_complete. intros i j E. apply in_prod.
    + exact (proj1 (bisim_step E)).
    + exact (proj1 (proj2 (bisim_step E))).
Qed.


Definition choose G H x :=
  match find (compare_vertices G H x) (verts H) with
  | Some y => y
  | None => 0
  end.
Lemma choose_spec G H x :
  (exists y, bisim G H x y) -> bisim G H x (choose G H x).
Proof.
  intros [y B]. unfold choose.
  destruct (find (compare_vertices G H x) (verts H)) as [a|] eqn:E.
  - apply find_some in E. apply compare_spec. tauto.
  - apply find_none with (x:=y) in E.
    + apply compare_spec in B. congruence.
    + exact (proj1 (proj2 (bisim_step B))).
Qed.
Lemma sharing_sym G H : sharing G H -> sharing H G.
Proof.
  intros [[A B] T]. split.
  - split; intros x X.
    + destruct (B x X) as [y h]. exists y. apply bisim_sym; auto.
    + destruct (A x X) as [y h]. exists y. apply bisim_sym; auto.
  - intros p q E. symmetry. apply T. intros x y D.
    symmetry. apply E. apply bisim_sym; auto.
Qed.
Lemma sharing_trans G H K : sharing G H -> sharing H K -> sharing G K.
Proof.
  intros [[A B] T] [[C D] U]. split.
  - split; intros x X.
    + destruct (A x X) as [y J].
      destruct (C y (proj1 (proj2 (bisim_step J)))) as [z F].
      exists z. eapply bisim_trans; eauto.
    + destruct (D x X) as [y J].
      destruct (B y (proj1 (bisim_step J))) as [z F].
      exists z. eapply bisim_trans; eauto.
  - intros p q E. transitivity (mass H (fun i => q (choose H K i))).
    + apply T. intros x y J. apply E. eapply bisim_trans; [exact J|].
      apply choose_spec, C. exact (proj1 (proj2 (bisim_step J))).
    + apply U. intros y z J. destruct (B y (proj1 (bisim_step J))) as [x F].
      transitivity (p x); [symmetry|]; apply E; eapply bisim_trans; [exact F| |exact F|exact J].
      apply choose_spec. eauto.
Qed.
Lemma find_equal {A} (f g:A -> bool) l :
  (forall x, f x = g x) -> find f l = find g l.
Proof. intro E. induction l as [|x l IH]; simpl; auto. now rewrite E,IH. Qed.
Definition rep G := choose G G.
Lemma rep_bisim G (g:graph_ok G) x : live G x -> bisim G G x (rep G x).
Proof. intro hx. apply choose_spec. exists x. now apply bisim_refl. Qed.
Lemma rep_same G x y : bisim G G x y -> rep G x = rep G y.
Proof.
  intro B. unfold rep,choose. erewrite find_equal with (g:=compare_vertices G G y); [reflexivity|].
  intro a. apply Wiring.equal_booleans. rewrite !compare_spec. split; intro E.
  - eapply bisim_trans; [apply bisim_sym; exact B|exact E].
  - eapply bisim_trans; eauto.
Qed.
Lemma all_map_equal (R:relation) f g l k :
  (forall x y, R x y -> (f x:nat) = g y) ->
  Forall2 R l k -> map f l = map g k.
Proof. intros H A. induction A; simpl; auto. f_equal; auto. Qed.

Definition normal G :=
  Graph (filter (fun x => rep G x =? x) (verts G)) (label G)
        (fun x => map (rep G) (args G x))
        (fun x => mass G (fun y => rep G y =? x)).
Definition minimal G :=
  forall x y, bisim G G x y -> x=y.
Lemma normal_live G x : live (normal G) x <-> live G x /\ rep G x = x.
Proof.
  change (In x (filter (fun x => rep G x =? x) (verts G)) <-> live G x /\ rep G x = x).
  rewrite filter_In, Nat.eqb_eq. reflexivity.
Qed.
Lemma rep_live G (g:graph_ok G) x : live G x -> live (normal G) (rep G x).
Proof.
  intro L. pose proof (rep_bisim g x L) as E.
  apply normal_live. split; [exact (proj1 (proj2 (bisim_step E)))|].
  symmetry. apply rep_same; auto.
Qed.
Lemma normal_ok G (g:graph_ok G) : graph_ok (normal G).
Proof.
  constructor.
  - apply NoDup_filter, once; auto.
  - intros x y hx hy. apply normal_live in hx. apply in_map_iff in hy.
    destruct hy as (z & <- & hz). apply rep_live; auto.
    eapply closed_args; eauto. exact (proj1 hx).
  - intros x a hx e. apply normal_live in hx.
    change (map (rep G) (args G x) = []).
    rewrite (leaf g x (proj1 hx) e); auto.
Qed.


Lemma normal_signature a G : Wiring.Good a G -> Wiring.Good a (normal G).
Proof.
  intro A. pose proof (normal_ok (wf_from_signature A)) as N. constructor.
  - exact (once N).
  - intros x X. apply normal_live in X.
    change (length (map (rep G) (args G x)) = Wiring.degree a (label G x)).
    rewrite length_map. now apply (Wiring.shape A), X.
  - exact (closed_args N).
Qed.

Lemma pair_projection (f:nat->nat) l (R:relation) :
  (forall x, In x l -> R x (f x)) -> Forall2 R l (map f l).
Proof.
  induction l as [|x l IH]; intros H; simpl; constructor.
  - apply H. simpl. auto.
  - apply IH. intros. apply H. simpl. auto.
Qed.
Lemma bisim_projection G (g:graph_ok G) x :
  live G x -> bisim G (normal G) x (rep G x).
Proof.
  intro X. exists (fun u v => live G u /\ rep G u=v). split; [|auto].
  intros u v [U <-]. destruct (bisim_step (rep_bisim g u U)) as (_ & _ & K & A).
  split; [exact U|]. split; [now apply rep_live|]. split; [exact K|].
  change (Forall2 (fun u v => live G u /\ rep G u=v) (args G u) (map (rep G) (args G (rep G u)))).
  rewrite <- (all_map_equal (rep G) (rep G) (@rep_same G) A).
  apply pair_projection. intros y Y. split; auto. eapply closed_args; eauto.
Qed.
Lemma projection_back G (g:graph_ok G) x :
  live (normal G) x -> bisim G (normal G) x x.
Proof.
  intros X. apply normal_live in X. destruct X as [U E].
  now rewrite <- E at 2; apply bisim_projection.
Qed.
Lemma normal_minimal G (g:graph_ok G) : minimal (normal G).
Proof.
  intros x y B. destruct (bisim_step B) as (X & Y & _).
  assert (b:bisim G G x y).
  { eapply bisim_trans; [apply projection_back; eauto|].
    eapply bisim_trans; [exact B|apply bisim_sym, projection_back; auto]. }
  apply normal_live in X,Y. pose proof (rep_same b). destruct X,Y. congruence.
Qed.
Lemma normal_mass G (g:graph_ok G) p :
  mass (normal G) p = mass G (fun x => p (rep G x)).
Proof.
  set (f:=fun x y => if p x && (rep G y =? x) then roots G y else 0).
  transitivity (Wiring.vsum (verts (normal G)) (fun x => Wiring.vsum (verts G) (f x))).
  - apply Wiring.vsum_ext. intros x X. unfold f. destruct (p x).
    + reflexivity.
    + symmetry. apply Wiring.vsum_zero.
  - rewrite vsum_swap. apply Wiring.vsum_ext. intros x X. unfold f.
    rewrite vsum_indicator; [reflexivity|exact (once (normal_ok g))|now apply rep_live].
Qed.
Lemma normal_sharing G (g:graph_ok G) : sharing G (normal G).
Proof.
  split.
  - split; intros x X.
    + exists (rep G x). now apply bisim_projection.
    + exists x. now apply projection_back.
  - intros p q A. rewrite (normal_mass g q).
    apply Wiring.vsum_ext. intros x X.
    now rewrite (A _ _ (bisim_projection g x X)).
Qed.


From Coq Require Import Sorting.Permutation.
Definition equimorphism G H (f:nat->nat) :=
  Permutation (map f (verts G)) (verts H) /\
  forall x, live G x ->
    label G x = label H (f x) /\ roots G x = roots H (f x) /\
    map f (args G x) = args H (f x).
Definition equimorphic (G H:graph) := exists f, equimorphism G H f.

Lemma vsum_perm l k f : Permutation l k -> Wiring.vsum l f = Wiring.vsum k f.
Proof. induction 1; simpl; lia. Qed.
Lemma vsum_map (f:nat -> nat) l g :
  Wiring.vsum (map f l) g = Wiring.vsum l (fun i => g (f i)).
Proof. induction l; simpl; congruence. Qed.
Lemma equimorphism_rel G H f (E:equimorphism G H f) (g:graph_ok G) x :
  live G x -> bisim G H x (f x).
Proof.
  intro X. exists (fun u v => live G u /\ f u=v). split; [|auto].
  intros u v [U <-]. destruct E as [P D].
  destruct (D u U) as (L & _ & A). split; [auto|]. split.
  - eapply Permutation_in; [exact P|]. apply in_map; auto.
  - rewrite <- A. split; auto. apply pair_projection.
    intros y Y. split; auto. eapply closed_args; eauto.
Qed.
Theorem Prop13_equimorphism G H (g:graph_ok G) :
  equimorphic G H -> sharing G H.
Proof.
  intros [f E]. pose proof (equimorphism_rel E g) as B.
  destruct E as [P D]. split.
  - split; intros x X.
    + eauto.
    + pose proof (Permutation_in _ (Permutation_sym P) X) as K.
      apply in_map_iff in K. destruct K as (y & <- & Y). eauto.
  - intros p q A. unfold mass,weight.
    erewrite <- (vsum_perm _ P). rewrite vsum_map.
    apply Wiring.vsum_ext. intros x X.
    now rewrite (A _ _ (B x X)), (proj1 (proj2 (D x X))).
Qed.

Lemma mass_one G (g:graph_ok G) x : live G x ->
   mass G (fun y => x =? y) = roots G x.
Proof.
  intro X. transitivity (Wiring.vsum (verts G)
     (fun y => if true && (x =? y) then roots G x else 0)).
  - apply Wiring.vsum_ext. intros y _. simpl. destruct (x =? y) eqn:E; auto.
    now apply Nat.eqb_eq in E; subst.
  - exact (vsum_indicator x (fun _=>true) (roots G x) (once g) X).
Qed.
Lemma matched_roots G H (g:graph_ok G) (h:graph_ok H)
  (m:minimal G) (n:minimal H) (s:sharing G H) x y :
  bisim G H x y -> roots G x = roots H y.
Proof.
  intro B. destruct (bisim_step B) as (X & Y & _).
  rewrite <- (mass_one g x X), <- (mass_one h y Y).
  apply (proj2 s). intros a b D. apply Wiring.equal_booleans.
  rewrite !Nat.eqb_eq. split; intro E.
  - subst a. apply n. eapply bisim_trans; [apply bisim_sym; exact B|exact D].
  - subst b. apply m. eapply bisim_trans; [exact B|apply bisim_sym; exact D].
Qed.

Lemma image_unique (f:nat->nat) l :
  NoDup l -> (forall i j, In i l -> In j l -> f i=f j -> i=j) ->
  NoDup (map f l).
Proof.
  induction 1 as [|x l N U IH]; intro E; simpl; constructor.
  - intro I. apply in_map_iff in I. destruct I as (y & A & Y).
    assert (y=x) by (apply E; simpl; auto). congruence.
  - apply IH. intros i j I J K. apply E; simpl; auto.
Qed.
Lemma minimal_equimorphic G H (g:graph_ok G) (h:graph_ok H)
      (m:minimal G) (n:minimal H) (s:sharing G H) : equimorphic G H.
Proof.
  assert (k:forall x, live G x -> bisim G H x (choose G H x)).
  { intros x X. apply choose_spec. apply (proj1 (proj1 s)); auto. }
  assert (r:forall x y, bisim G H x y -> choose G H x=y).
  { intros x y E. apply n. eapply bisim_trans; [|exact E].
    apply bisim_sym, k. exact (proj1 (bisim_step E)). }
  exists (choose G H). split.
  - apply NoDup_Permutation.
    + apply image_unique; [apply once; auto|]. intros x y X Y E.
      apply m. eapply bisim_trans; [exact (k x X)|].
      rewrite E. apply bisim_sym. auto.
    + exact (once h).
    + intro y. rewrite in_map_iff. split.
      * intros [x [<- X]]. exact (proj1 (proj2 (bisim_step (k x X)))).
      * intro Y. destruct (proj2 (proj1 s) y Y) as [x B].
        exists x. split; [now apply r|exact (proj1 (bisim_step B))].
  - intros x X. pose proof (k x X) as b.
    destruct (bisim_step b) as (_ & _ & L & A).
    split; auto. split; [apply (matched_roots g h m n s b)|].
    pose proof (all_map_equal (choose G H) (fun i => i) r A) as Q.
    now rewrite map_id in Q.
Qed.

Theorem sharing_iff_normal G H (g:graph_ok G) (h:graph_ok H) :
  sharing G H <-> equimorphic (normal G) (normal H).
Proof.
  split; intro e.
  - apply minimal_equimorphic; auto using normal_ok,normal_minimal.
    eapply sharing_trans; [apply sharing_sym; exact (normal_sharing g)|].
    eapply sharing_trans; [exact e|exact (normal_sharing h)].
  - eapply sharing_trans; [exact (normal_sharing g)|].
    eapply sharing_trans; [exact (Prop13_equimorphism (normal_ok g) e)|].
    apply sharing_sym. exact (normal_sharing h).
Qed.


Theorem Prop13_labels G H (s:sharing G H) :
  (forall l, (exists x, live G x /\ label G x = l) <->
             (exists y, live H y /\ label H y = l)) /\
  (forall l, mass G (fun x => if tag_eq (label G x) l then true else false)
           = mass H (fun y => if tag_eq (label H y) l then true else false)).
Proof.
  destruct s as [[A B] E]. split.
  - intro k. split; intros [x [X L]].
    + destruct (A x X) as [y D]. destruct (bisim_step D) as (_ & Y & J & _).
      exists y. split; auto. congruence.
    + destruct (B x X) as [y D]. destruct (bisim_step D) as (Y & _ & J & _).
      exists y. split; auto. congruence.
  - intro k. apply E. intros x y D.
    destruct (bisim_step D) as (_ & _ & J & _). now rewrite J.
Qed.

(* Reindex two independently chosen right contexts against their common
   left context. The embeddings need not have disjoint ranges from one
   result to the other. Each sum is vertex-disjoint internally. *)
Definition copy_into D G (i:nat->nat) :=
  forall x, live D x ->
    label D x = label G (i x) /\ roots D x = roots G (i x) /\
    map i (args D x) = args G (i x).
Definition transported_sum R C G i :=
  Permutation (verts R ++ map i (verts C)) (verts G) /\
  copy_into R G (fun x=>x) /\ copy_into C G i.

Lemma copied_bisim D G i (d:graph_ok D)
      (K:copy_into D G i) (V:forall x, live D x -> live G (i x)) x :
  live D x -> bisim D G x (i x).
Proof.
  intro X. exists (fun x y => live D x /\ i x = y). split; [|auto].
  intros a b [A <-]. destruct (K _ A) as [L [_ E]].
  rewrite <- E. repeat split; auto. apply pair_projection.
  intros z Z. split; auto. eapply closed_args; eauto.
Qed.
Lemma copied_left R C G i (r:graph_ok R) (S:transported_sum R C G i) x :
  live R x -> bisim R G x x.
Proof.
  destruct S as (P & E & F). apply (copied_bisim r E).
  intros y Y. eapply Permutation_in; [exact P|]. apply in_or_app; auto.
Qed.
Lemma copied_right R C G i (c:graph_ok C) (S:transported_sum R C G i) x :
  live C x -> bisim C G x (i x).
Proof.
  destruct S as (P & E & F). apply (copied_bisim c F).
  intros y Y. eapply Permutation_in; [exact P|].
  apply in_or_app. right. now apply in_map.
Qed.
Lemma copied_split R C G i (S:transported_sum R C G i) x :
  live G x -> live R x \/ exists y, live C y /\ i y=x.
Proof.
  intro X. pose proof (Permutation_in _ (Permutation_sym (proj1 S)) X) as e.
  apply in_app_or in e. destruct e as [A|B]; [now left|].
  apply in_map_iff in B. right. firstorder.
Qed.
Lemma shared_left R C G H i j (r:graph_ok R)
    (S:transported_sum R C G i) (T:transported_sum R C H j) x :
  live R x -> bisim G H x x.
Proof.
  intro X. eapply bisim_trans; [apply bisim_sym; exact (copied_left r S x X)|].
  exact (copied_left r T x X).
Qed.
Lemma shared_right R C G H i j (c:graph_ok C)
    (S:transported_sum R C G i) (T:transported_sum R C H j) x :
  live C x -> bisim G H (i x) (j x).
Proof.
  intro X. eapply bisim_trans; [apply bisim_sym; exact (copied_right c S x X)|].
  exact (copied_right c T x X).
Qed.

Lemma vsum_plus l k f :
  Wiring.vsum (l++k) f = Wiring.vsum l f + Wiring.vsum k f.
Proof. induction l; simpl; lia. Qed.
Lemma sum_transport R C G H i j (S:transported_sum R C G i)
    (T:transported_sum R C H j) f h :
  (forall x, live R x -> f x=h x) ->
  (forall x, live C x -> f (i x) = h (j x)) ->
  Wiring.vsum (verts G) f = Wiring.vsum (verts H) h.
Proof.
  intros A B. rewrite <- (vsum_perm f (proj1 S)), <- (vsum_perm h (proj1 T)).
  rewrite !vsum_plus, !vsum_map. f_equal; apply Wiring.vsum_ext; auto.
Qed.

Lemma sharing_transport R C G H i j (r:graph_ok R) (c:graph_ok C)
    (S:transported_sum R C G i) (T:transported_sum R C H j) :
    sharing G H.
Proof.
  split.
  - split; intros x X.
    + destruct (copied_split S x X) as [A|(z & Z & <-)].
      * exists x. exact (shared_left r S T x A).
      * exists (j z). exact (shared_right c S T z Z).
    + destruct (copied_split T x X) as [A|(z & Z & <-)].
      * exists x. exact (shared_left r S T x A).
      * exists (i z). exact (shared_right c S T z Z).
  - intros p q E. apply (sum_transport S T).
    + intros x X. rewrite (E _ _ (shared_left r S T x X)).
      now rewrite <- (proj1 (proj2 (proj1 (proj2 S) x X))),
                  <- (proj1 (proj2 (proj1 (proj2 T) x X))).
    + intros x X. rewrite (E _ _ (shared_right c S T x X)).
      now rewrite <- (proj1 (proj2 (proj2 (proj2 S) x X))),
                  <- (proj1 (proj2 (proj2 (proj2 T) x X))).
Qed.


Lemma sum_edges l (p:nat->bool) :
  Wiring.vsum l (fun x => if p x then 1 else 0) = length (filter p l).
Proof. induction l as [|x l IH]; simpl; auto. destruct (p x); simpl; auto. Qed.
Lemma debit_edges G W (p:nat->bool) (g:graph_ok G) :
  debits G W p = Wiring.vsum (verts G) (fun y =>
    Wiring.vsum (args G y) (fun x =>
       if negb (keep W x) && p (resolve G W x) then 1 else 0)).
Proof.
  set (q:=fun x => negb (keep W x) && p (resolve G W x)).
  transitivity (Wiring.vsum (verts G)
      (fun x=>count_occ Nat.eq_dec (filter q (edge_heads G)) x)).
  - apply Wiring.vsum_ext. intros x _. rewrite Wiring.filter_occ. reflexivity.
  - rewrite Wiring.occurrence_sum.
    + rewrite <- sum_edges. unfold edge_heads,Wiring.heads. change
        (Wiring.vsum (flat_map (args G) (verts G)) (fun x=>if q x then 1 else 0) =
         Wiring.vsum (verts G) (fun y =>
          Wiring.vsum (args G y) (fun x=>if q x then 1 else 0))).
      generalize (verts G). intro l. induction l; simpl; auto.
      rewrite vsum_plus,IHl. reflexivity.
    + exact (once g).
    + intros z Z. apply filter_In in Z. destruct Z as [Z _].
      apply in_flat_map in Z. destruct Z as (y & Y & A). eapply closed_args; eauto.
Qed.
Lemma charge_transport R C G H i j W U
    (r:graph_ok R) (c:graph_ok C) (g:graph_ok G) (h:graph_ok H)
    (S:transported_sum R C G i) (T:transported_sum R C H j)
    (P:preserve G H W U)
    (A:forall x, live R x -> keep W x = keep U x)
    (B:forall x, live C x -> keep W (i x) = keep U (j x)):
    same_charges G H W U.
Proof.
  intros p q E. rewrite (debit_edges W p g), (debit_edges U q h).
  apply (sum_transport S T).
  - intros x X.
    rewrite <- (proj2 (proj2 (proj1 (proj2 S) x X))),
            <- (proj2 (proj2 (proj1 (proj2 T) x X))).
    rewrite !map_id. apply Wiring.vsum_ext. intros y Y.
    pose proof (closed_args r x y X Y) as L.
    now rewrite (A y L), (E _ _ (P _ _ (shared_left r S T y L))).
  - intros x X.
    rewrite <- (proj2 (proj2 (proj2 (proj2 S) x X))),
            <- (proj2 (proj2 (proj2 (proj2 T) x X))).
    rewrite !vsum_map. apply Wiring.vsum_ext. intros y Y.
    pose proof (closed_args c x y X Y) as L.
    now rewrite (B y L), (E _ _ (P _ _ (shared_right c S T y L))).
Qed.


(* Compatibility after identifying the left context C by its two
   equimorphisms i and j. Agreement of targets is tested in the
   corresponding right sum, in which the context embeds unchanged. *)
Definition compatible_over L R C G (B W:board) i (eta:nat -> nat) :=
   (forall s x a, live L s -> live R x -> label L s = inr a ->
      label R x = inr a ->
      match B s, W x with
      | None,None => True
      | Some t,Some v => live C t /\ bisim G G (i t) v
      | _,_ => False
      end) /\
   (forall t, live C t -> W (i t) = option_map eta (B t)) /\
   (forall t v, live C t -> W (i t) = Some v -> live R v).

Section TwoContexts.
Context {L R C G H:graph} {i j eta:nat->nat} {B W U:board}.
Hypotheses (r:graph_ok R) (c:graph_ok C)
  (S:transported_sum R C G i) (T:transported_sum R C H j)
  (nv:no_new_variables L R)
  (p:compatible_over L R C G B W i eta)
  (q:compatible_over L R C H B U j eta)
  (w:Wiring.valid G W) (u:Wiring.valid H U).

Lemma pattern_edge x v : live R x -> W x = Some v ->
  exists t, U x = Some t /\ bisim G H v t.
Proof.
  intros X Y. destruct (Wiring.typed (proj1 w) x Y) as (_ & [a A] & _).
  assert (K:label R x = inr a).
  { rewrite (proj1 (proj1 (proj2 S) x X)). exact A. }
  destruct (nv x X K) as (s & D & F).
  pose proof (proj1 p s x a D X F K) as J.
  pose proof (proj1 q s x a D X F K) as J'.
  rewrite Y in J. destruct (B s) as [z|]; [|contradiction].
  destruct (U x) as [t|]; [|contradiction].
  destruct J as [Z b], J' as [_ b']. exists t. split; auto.
  eapply bisim_trans; [exact (bisim_sym b)|].
  eapply bisim_trans; [exact (shared_right c S T z Z)|exact b'].
Qed.

Lemma attachment_equal x : live C x -> W (i x) = U (j x).
Proof.
  intro X. rewrite (proj1 (proj2 p) x X), (proj1 (proj2 q) x X); auto.
Qed.
Lemma transported_matches : matches G H W U.
Proof.
  intros x v X D. destruct (copied_split S x X) as [A|(t & Y & <-)].
  - destruct (pattern_edge A D) as (z & F & J).
    destruct (bisim_step (shared_left r S T x A)) as (_ & M & E & _).
    exists x,z. auto.
  - destruct (bisim_step (shared_right c S T t Y)) as (_ & M & E & _).
    pose proof (proj2 (proj2 p) t v Y D) as V.
    exists (j t),v. repeat split; auto.
    + rewrite <- (attachment_equal t Y). exact D.
    + exact (shared_left r S T v V).
Qed.
End TwoContexts.


Lemma sends_bound G H W U (M:matches G H W U) a :
  bound G W a -> bound H U a.
Proof.
  intros (x & L & X & K). unfold keep,Wiring.keep in K.
  destruct (W x) as [t|] eqn:E; [|discriminate].
  destruct (M _ _ L E) as (y & z & Y & J & T & _).
  exists y. split; auto. split; [congruence|]. unfold keep,Wiring.keep. now rewrite T.
Qed.
Theorem Theorem84_transported a L R C G H i j eta B W U
    (r:graph_ok R) (c:graph_ok C) (g:Wiring.Good a G) (h:Wiring.Good a H)
    (S:transported_sum R C G i) (T:transported_sum R C H j)
    (nv:no_new_variables L R)
    (p:compatible_over L R C G B W i eta)
    (q:compatible_over L R C H B U j eta)
    (w:Wiring.valid G W) (u:Wiring.valid H U)
    (F:coherent G W) (K:coherent H U) :
    equimorphic (normal (output G W)) (normal (output H U)).
Proof.
  pose proof (transported_matches r c S T nv p q w) as M.
  pose proof (transported_matches r c T S nv q p u) as N.
  assert (l:same_labels G H W U).
  { intros a'. split; eauto using sends_bound. }
  pose proof (wf_from_signature g) as g'.
  pose proof (wf_from_signature h) as h'.
  apply (proj1 (sharing_iff_normal (output_ok g' w) (output_ok h' u))).
  apply (Lemma49_sharing g h w u F K l (sharing_transport r c S T) (or_intror M)).
  apply (charge_transport r c g' h' S T).
  - apply matching_lift; auto.
  - intros x X. destruct (bisim_step (shared_left r S T x X)) as (L' & Y & Z & _).
    apply (keep_agrees (proj1 F) (proj1 K) l x x L' Y Z).
  - intros x X. unfold keep,Wiring.keep. now rewrite (attachment_equal p q x X).
Qed.


Theorem Lemma10 a G (g:Wiring.Good a G) :
  exists D, Wiring.Good a D /\ minimal D /\ sharing G D /\
    forall E, Wiring.Good a E -> minimal E -> sharing G E -> equimorphic D E.
Proof.
  pose proof (wf_from_signature g) as g'.
  pose proof (normal_signature g) as sg.
  pose proof (normal_sharing g') as s.
  exists (normal G). split; [auto|]. split; [now apply normal_minimal|].
  split; [auto|]. intros E e n t.
  apply minimal_equimorphic; auto using normal_ok,normal_minimal.
  - apply (wf_from_signature e).
  - eapply sharing_trans; [exact (sharing_sym s)|exact t].
Qed.

(* Actual context copies D,E may have different vertex sets. *)
Definition disjoint_sum R D G := transported_sum R D G (fun x=>x).

Lemma reindex_sum R C D G i (k:disjoint_sum R D G)
      (e:equimorphism C D i) : transported_sum R C G i.
Proof.
  destruct k as (P & K & M). destruct e as [L E].
  rewrite map_id in P. split.
  - eapply Permutation_trans; [apply Permutation_app_head; exact L|exact P].
  - split; [exact K|]. intros x X.
    assert (Y:live D (i x)).
    { eapply Permutation_in; [exact L|]. apply in_map; auto. }
    destruct (M _ Y) as (l & m & n). destruct (E x X) as (p & q & r).
    rewrite map_id in n. repeat split; congruence.
Qed.

Definition compatible_context L R C D (B W:board) i (eta:nat->nat) :=
  equimorphism C D i /\
  (forall s x a, live L s -> live R x -> label L s = inr a ->
    label R x = inr a -> match B s, W x with
      | None,None => True
      | Some t,Some v => live C t /\ bisim D D (i t) v
      | _,_ => False
    end) /\
  (forall t, live C t -> W (i t)=option_map eta (B t)) /\
  (forall z v, live D z -> W z=Some v -> live R v).

Lemma compatible_copy L R C D G B W i eta
      (sum:disjoint_sum R D G)
      (comp:compatible_context L R C D B W i eta) :
      compatible_over L R C G B W i eta.
Proof.
  destruct sum as (P & K & M). rewrite map_id in P.
  assert (inc:component D G).
  { intros x X. destruct (M x X) as (A & _ & J). rewrite map_id in J.
    split; [|auto]. eapply Permutation_in; [exact P|]. now apply in_or_app; right. }
  destruct comp as ([E T] & U & V & A). split.
  - intros s x a Ls Rx b c. specialize (U s x a Ls Rx b c).
    destruct (B s) as [t|], (W x) as [v|]; auto.
    destruct U as [F Y]. split; [auto|exact (component_bisim inc Y)].
  - split; [auto|]. intros t v X Y. apply (A (i t) v); [|exact Y].
    eapply Permutation_in; [exact E|]. now apply in_map.
Qed.

Theorem Theorem84_contexts a L R C D E G H i j eta B W U
    (r:graph_ok R) (c:graph_ok C) (g:Wiring.Good a G) (h:Wiring.Good a H)
    (S:disjoint_sum R D G) (T:disjoint_sum R E H)
    (nv:no_new_variables L R)
    (p:compatible_context L R C D B W i eta)
    (q:compatible_context L R C E B U j eta)
    (w:Wiring.valid G W) (u:Wiring.valid H U)
    (F:coherent G W) (K:coherent H U) :
    equimorphic (normal (output G W)) (normal (output H U)).
Proof.
  exact (Theorem84_transported r c g h (reindex_sum S (proj1 p))
           (reindex_sum T (proj1 q)) nv (compatible_copy S p)
           (compatible_copy T q) w u F K).
Qed.


(* Reduce the aggregate charge test to one comparison per pointed class,
   without choice or extensionality. The list of representatives is the
   normal form of the first output. *)
Definition class_debit G H W v :=
  debits H W (compare_vertices G (output H W) v).

Lemma debit_partition G H W (g:graph_ok G)
    (h:Wiring.valid H W)
    (ev:equal_values G (output H W))
    p q (E:agree G (output H W) p q) :
  debits H W q = Wiring.vsum (verts (normal G))
      (fun v => if p v then class_debit G H W v else 0).
Proof.
  set (f := fun v x =>
    if p v && compare_vertices G (output H W) v (resolve H W x)
    then (if keep W x then 0 else Wiring.pred H x) else 0).
  transitivity (Wiring.vsum (verts (normal G)) (fun v => Wiring.vsum (verts H) (f v))).
  - rewrite vsum_swap. apply Wiring.vsum_ext. intros x X.
    pose proof (Wiring.rho_in x (proj1 h) X) as L.
    destruct (proj2 ev _ L) as (y & Y). pose proof (proj1 (bisim_step Y)) as l.
    pose proof (rep_live g y l) as r.
    pose proof (bisim_trans (bisim_sym (rep_bisim g y l)) Y) as B.
    transitivity (Wiring.vsum (verts (normal G))
        (fun z => if p z && (rep G y =? z)
                  then (if keep W x then 0 else Wiring.pred H x) else 0)).
    + rewrite vsum_indicator; [|exact (once (normal_ok g))|exact r].
      rewrite (E _ _ B). unfold resolve. destruct (keep W x), (q (Wiring.rho H W x)); auto.
    + apply Wiring.vsum_ext. intros z Z. unfold f.
      assert (K : (rep G y =? z) = compare_vertices G (output H W) z (resolve H W x)).
      { apply Wiring.equal_booleans. rewrite Nat.eqb_eq,compare_spec. split.
        - intro A. rewrite <- A. exact B.
        - intro A. pose proof (rep_same (bisim_trans Y (bisim_sym A))) as D.
          now rewrite D, (proj2 (proj1 (normal_live G z) Z)). }
      now rewrite K.
  - apply Wiring.vsum_ext. intros v V. unfold f. destruct (p v).
    + apply Wiring.vsum_ext. intros x _.
      destruct (keep W x), (compare_vertices G (output H W) v (resolve H W x)); auto.
    + apply Wiring.vsum_zero.
Qed.

Theorem Lemma49_by_class a G H W U
    (g:Wiring.Good a G) (h:Wiring.Good a H)
    (w:Wiring.valid G W) (u:Wiring.valid H U)
    (c:coherent G W) (d:coherent H U) (m:same_labels G H W U)
    (sh:sharing G H) (choice:pointed G H W U \/ matches G H W U)
    (eq:forall v, live (normal (output G W)) v ->
       class_debit (output G W) G W v = class_debit (output G W) H U v) :
    sharing (output G W) (output H U).
Proof.
  pose proof (wf_from_signature g) as g'. pose proof (wf_from_signature h) as h'.
  pose proof (output_ok g' w) as go.
  pose proof (proj2 (Lemma49_values g' h' w u c d m (proj1 sh) choice)) as V.
  apply (Lemma49_sharing g h w u c d m sh choice).
  intros p q E. assert (A:agree (output G W) (output G W) p p).
  { intros x y B. destruct (proj1 V y (proj1 (proj2 (bisim_step B)))) as [z D].
    transitivity (q z); [apply E; eapply bisim_trans; eauto|symmetry; now apply E]. }
  rewrite (debit_partition go w (proj1 (sharing_refl go)) A).
  rewrite (debit_partition go u V E).
  apply Wiring.vsum_ext. intros x X. now rewrite (eq x X).
Qed.


Definition strong_targets G (W:board) :=
  forall x y t v, live G x -> live G y -> label G x = label G y ->
         W x=Some t -> W y=Some v -> bisim G G t v.
Definition strong G W := coherent G W /\ strong_targets G W.
Definition combines (U V W:board) :=
  forall x y, W x=Some y <-> U x=Some y \/ V x=Some y.
Definition remainder G W x := length (verts G) - Wiring.measure G W x.
Lemma remainder_decreases G W x y (w:Wiring.valid G W) :
  W x=Some y -> remainder G W y < remainder G W x.
Proof.
  intro E. unfold remainder.
  pose proof (Wiring.decreases x (proj1 w) E).
  pose proof (filter_length_le (Wiring.anc G W y) (verts G)).
  unfold Wiring.measure,verts in *. lia.
Qed.


Section CoherentUnion.
Context {G:graph} {U V W:board}.
Hypotheses (g:graph_ok G) (u:Wiring.valid G U) (w:Wiring.valid G W)
           (cu:coherent G U) (fv:full G V) (t:strong_targets G V)
           (A:combines U V W).

Lemma dead_union x : keep W x=false <-> keep U x=false \/ keep V x=false.
Proof.
  unfold keep. rewrite !Wiring.keep_iff. unfold Wiring.dead.
  split.
  - intros [y e]. apply A in e. destruct e; eauto.
  - intros [[y e]|[y e]]; exists y; apply A; auto.
Qed.
Lemma full_union : full G W.
Proof.
  intros x y X Y E. pose proof (proj1 cu x y X Y E) as Uxy.
  pose proof (fv x y X Y E) as Vxy. pose proof (dead_union x) as Dx.
  pose proof (dead_union y) as Dy. rewrite Uxy,Vxy in Dx.
  destruct (keep W x), (keep W y); intuition discriminate.
Qed.

Definition through x y :=
  bisim (output G U) (output G U) (resolve G U x) (resolve G U y).

Lemma advance_union n x y :
  remainder G W x + remainder G W y < n ->
  live G x -> live G y -> through x y ->
  through (resolve G W x) (resolve G W y).
Proof.
  revert x y. induction n; intros x y L X Y R; [lia|].
  unfold through in *. unfold resolve in *.
  destruct (U x) as [s|] eqn:Ux.
  - assert (D:W x=Some s) by (apply A; auto).
    rewrite (Wiring.rho_step x (proj1 w) D).
    rewrite (Wiring.rho_step x (proj1 u) Ux) in R.
    destruct (Wiring.typed (proj1 w) x D) as [_ [_ Xs]].
    pose proof (remainder_decreases x w D). apply IHn; auto; lia.
  - destruct (U y) as [s|] eqn:Uy.
    + assert (D:W y=Some s) by (apply A; auto).
      rewrite (Wiring.rho_step y (proj1 w) D).
      rewrite (Wiring.rho_step y (proj1 u) Uy) in R.
      destruct (Wiring.typed (proj1 w) y D) as [_ [_ Ys]].
      pose proof (remainder_decreases y w D). apply IHn; auto; lia.
    + rewrite (Wiring.unchanged G U x Ux),(Wiring.unchanged G U y Uy) in R.
      assert (E:label G x = label G y) by (exact (proj1 (proj2 (proj2 (bisim_step R))))).
      pose proof (full_union x y X Y E) as F.
      unfold keep,Wiring.keep in F. destruct (W x) as [s|] eqn:Wx, (W y) as [z|] eqn:Wy;
        try discriminate.
      * rewrite (Wiring.rho_step x (proj1 w) Wx), (Wiring.rho_step y (proj1 w) Wy).
        destruct (Wiring.typed (proj1 w) x Wx) as [_ [_ Xs]].
        destruct (Wiring.typed (proj1 w) y Wy) as [_ [_ Yz]].
        pose proof (remainder_decreases x w Wx).
        pose proof (remainder_decreases y w Wy).
        apply IHn; auto; [lia|]. apply Lemma47_coherent; auto.
        apply (t X Y E); apply A in Wx; apply A in Wy;
          destruct Wx,Wy; congruence.
      * rewrite (Wiring.unchanged G W x Wx),(Wiring.unchanged G W y Wy).
        rewrite (Wiring.unchanged G U x Ux),(Wiring.unchanged G U y Uy). assumption.
Qed.

Lemma survivor_U x : live (output G W) x -> resolve G U x = x.
Proof.
  intro L. apply output_live in L. destruct L as [_ K].
  apply resolve_id. destruct (keep U x) eqn:E; auto.
  assert (F:keep W x=false) by (apply dead_union; auto). congruence.
Qed.

Definition resting x y :=
  live (output G W) x /\ live (output G W) y /\ through x y.

Lemma lift_successors l k :
  Forall2 (bisim (output G U) (output G U))
      (map (resolve G U) l) (map (resolve G U) k) ->
  (forall x, In x l -> live G x) ->
  (forall x, In x k -> live G x) ->
  Forall2 resting (map (resolve G W) l) (map (resolve G W) k).
Proof.
  revert k. induction l as [|x l IH]; intros [|y k] J X Y;
    simpl in *; inversion J; subst; constructor.
  - split; [apply Wiring.rho_in; [exact (proj1 w)|apply X;auto]|].
    split; [apply Wiring.rho_in; [exact (proj1 w)|apply Y;auto]|].
    eapply (@advance_union (S (remainder G W x + remainder G W y)) x y);
      [lia|auto|auto|]. assumption.
  - apply IH; auto.
Qed.
Lemma resting_sim : simulation (output G W) (output G W) resting.
Proof.
  intros x y (X & Y & R). unfold through in R.
  rewrite (survivor_U x X), (survivor_U y Y) in R.
  destruct (bisim_step R) as (_ & _ & L & H).
  repeat split; auto.
  - apply lift_successors; [exact H| |].
    + intros z Z. apply (closed_args g x z (proj1 (proj1 (output_live _ _ _) X)) Z).
    + intros z Z. apply (closed_args g y z (proj1 (proj1 (output_live _ _ _) Y)) Z).
Qed.

Lemma combine_coherent : coherent G W.
Proof.
  split; [apply full_union|].
  intros x y X Y L K T.
  exists resting. split; [apply resting_sim|].
  split; [apply Wiring.rho_in; [exact (proj1 w)|auto]|].
  split; [apply Wiring.rho_in; [exact (proj1 w)|auto]|].
  apply (@advance_union (S (remainder G W x + remainder G W y)) x y); auto.
  - unfold through. apply Lemma47_coherent; auto.
    unfold keep,Wiring.keep in K. destruct (W x) as [s|] eqn:E; [|discriminate].
    destruct (Wiring.typed (proj1 w) x E) as (_ & [a A'] & _).
    apply (sprouts_match g g x y (a:=a)); unfold label in *; auto; congruence.
Qed.
End CoherentUnion.

Theorem Lemma52 G W (g:graph_ok G) (w:Wiring.valid G W) :
  coherent G W <->
  exists U V, combines U V W /\ Wiring.valid G U /\ Wiring.valid G V /\
    coherent G U /\ strong G V.
Proof.
  split.
  - intro E. exists W,(fun _ => None). split; [intros x y; intuition discriminate|].
    split; auto. split.
    + apply (Wiring.valid_subset w). intros x y H. discriminate.
    + split; [assumption|]. split.
      * split; [intros x y X Y L; reflexivity|].
        intros x y X Y L K. discriminate.
      * intros x y s t X Y L K. discriminate.
  - intros (U & V & A & u & v & cu & [[f _] t]).
    exact (combine_coherent g u w cu f t A).
Qed.

