(* Section 8.  Reading finite trees inside a larger graph with arbitrary
   other components.  Only the vertices reachable in the given view
   are used, including when the initial head itself is wired. *)
From Coq Require Import Arith List Lia Sorting.Permutation.
Require Import Terms TermsForward.
Import TermDrag NamedTrees ListNotations.

Lemma bisim_unroll G H n : forall x y,
  Sg.bisim G H x y -> unroll G n x = unroll H n y.
Proof.
  induction n as [|n IH]; intros x y B; [reflexivity|].
  destruct (Sg.bisim_step B) as [_ [_ [L E]]].
  unfold Sg.label in L. unfold Sg.args in E. simpl. rewrite L.
  assert (V:map (unroll G n) (W.exits G x) = map (unroll H n) (W.exits H y)).
  { clear B L. induction E; simpl; [reflexivity|].
    f_equal; auto. }
  now rewrite V.
Qed.

Lemma bisim_reads G H x y s t :
  read_graph G x s -> read_graph H y t -> Sg.bisim G H x y -> s=t.
Proof.
  intros [l [X _]] [k [Y _]] B.
  set (n:=length l + length k).
  destruct (proj1 (enough G) _ _ _ X n ltac:(unfold n; lia)) as [U _].
  destruct (proj1 (enough H) _ _ _ Y n ltac:(unfold n; lia)) as [V _].
  rewrite <- U, <- V. now apply bisim_unroll.
Qed.

Definition supplied_values G w (theta:subst) l :=
  forall x a, In x l -> W.lbl G x=inr a ->
    read_graph (W.wired G w) (W.rho G w x) (theta a).

Lemma subst_views G w (theta:subst) (V:W.valid G w) :
 (forall p i l, view (shape G) p i l ->
    incl l (W.names G) -> supplied_values G w theta l ->
    read_graph (W.wired G w) (W.rho G w i) (inst theta p)) /\
 (forall f h l, views (shape G) f h l ->
    incl l (W.names G) -> supplied_values G w theta l ->
    exists k, views (shape (W.wired G w)) (finst theta f) (map (W.rho G w) h) k /\
              incl k (W.names (W.wired G w))).
Proof.
  apply two_ind.
  - intros a i M _ _ S. apply S; [now left|exact M].
  - intros a i f h l M E F IH I S.
    destruct IH as [k [K T]].
    + intros x X. apply I. now right.
    + intros x b X. apply S. now right.
    + pose proof (@W.internal_stays G w i (W.typed (proj1 V)) (ex_intro _ a M)) as P.
      pose proof (@W.unchanged G w i P) as Eq.
      exists (i::k). split.
      * rewrite Eq. apply (@branch _ a i (finst theta f) (map (W.rho G w) h) k).
        -- exact M.
        -- simpl in E |- *. now rewrite E.
        -- exact K.
      * intros x [<-|X]; [|now apply T].
        apply W.alive. split; [apply I;now left|exact P].
  - intros _ _. exists []. split; [constructor|intros x []].
  - intros t i l f h k A IH B J I S.
    destruct IH as [m [C D]].
    + intros x X. apply I,in_app_iff; auto.
    + intros x a X. apply S,in_app_iff; auto.
    + destruct J as [n [E F]].
      * intros x X. apply I,in_app_iff; auto.
      * intros x a X. apply S,in_app_iff; auto.
      * exists (m++n). split; [now constructor|].
        intros x X. apply in_app_iff in X. destruct X;auto.
Qed.

Lemma subst_view G w l p i (theta:subst) :
  W.valid G w -> view (shape G) p i l -> incl l (W.names G) ->
  (forall x a, In x l -> W.lbl G x=inr a ->
     read_graph (W.wired G w) (W.rho G w x) (theta a)) ->
  read_graph (W.wired G w) (W.rho G w i) (inst theta p).
Proof. intro V. exact (proj1 (subst_views G w theta V) p i l). Qed.

Lemma port_occurs A :
  (forall p i l, view A p i l -> forall a, In a (vars p) ->
     exists x, In x l /\ mark A x=inr a) /\
  (forall f h k, views A f h k -> forall a, In a (fvars f) ->
     exists x, In x k /\ mark A x=inr a).
Proof.
  apply two_ind.
  - intros b i M _ a [<-|[]]. exists i; split; [now left|exact M].
  - intros b i f h l M E F IH a X.
    destruct (IH a X) as [x [L N]]. exists x; split; [now right|auto].
  - intros a [].
  - intros t i l f h k A0 IH B J a X. simpl in X. apply in_app_iff in X.
    destruct X as [X|X].
    + destruct (IH a X) as [x [L N]]. exists x. rewrite in_app_iff. auto.
    + destruct (J a X) as [x [L N]]. exists x. rewrite in_app_iff. auto.
Qed.

Lemma port_exists A p i l a :
  view A p i l -> In a (vars p) -> exists x, In x l /\ mark A x=inr a.
Proof. intro T. exact (proj1 (port_occurs A) p i l T a). Qed.

Lemma unchanged_view G w l p i :
  W.valid G w -> view (shape G) p i l -> incl l (W.names G) ->
  (forall x, In x l -> w x=None) -> read_graph (W.wired G w) i p.
Proof.
  intros _ V I U. exists l. split.
  - eapply (proj1 (transport _ _)); [exact V|].
    intros x X. split; [reflexivity|].
    change (W.exits G x = map (W.rho G w) (W.exits G x)).
    rewrite <- (map_id (W.exits G x)) at 1. apply map_ext_in.
    intros y Y. symmetry. apply W.unchanged, U.
    eapply Permutation_in; [exact (proj1 (balance _) _ _ _ V)|].
    right. apply in_flat_map. exists x; auto.
  - intros x X. apply W.alive. auto.
Qed.

(* Choice over the finite list of variables, without a global choice axiom. *)
Lemma pick_values (P:nat->tree->Prop) (xs:list nat) :
  (forall a, In a xs -> exists v, P a v) ->
  exists theta:subst, forall a, In a xs -> P a (theta a).
Proof.
  induction xs as [|x xs IH]; intro M.
  - exists spr. intros a [].
  - destruct (M x (or_introl eq_refl)) as [v V].
    destruct (IH (fun a I => M a (or_intror I))) as [theta T].
    exists (fun a => if Nat.eq_dec a x then v else theta a).
    intros a H. destruct (Nat.eq_dec a x) as [->|N]; [exact V|].
    apply T. destruct H as [E|H]; [congruence|exact H].
Qed.
