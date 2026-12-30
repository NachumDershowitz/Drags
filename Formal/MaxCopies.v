(* Section 8.  Index each pool by the variable, before applying the
   substitution. Equal substitution values never identify two copies.
   A label at a different position in a list denotes a different copy. *)
From Coq Require Import Arith List Lia Sorting.Permutation.
Require Import Terms.
Import TermDrag ListNotations.

Definition renameN (n:nat) : subst := fun x => spr (n+x).

Lemma renameN_vars n t :
  vars (inst (renameN n) t) = map (Nat.add n) (vars t).
Proof.
  rewrite (proj1 (variables _)). generalize (vars t).
  induction l; simpl; auto.
Qed.

Lemma connect_at theta n x : connect theta n (n+x) = Some (theta x).
Proof.
  unfold connect. rewrite (proj2 (Nat.leb_le _ _) (Nat.le_add_r n x)).
  replace (n+x-n) with x by lia. reflexivity.
Qed.

Lemma renameN_inst n theta t :
  inst (read (connect theta n)) (inst (renameN n) t) = inst theta t.
Proof.
  rewrite (proj1 (comp _ _)). apply (proj1 (agree _ _)).
  intros x _. change (read (connect theta n) (n+x) = theta x).
  unfold read. now rewrite connect_at.
Qed.

Lemma renameN_inventory n theta t :
  inventory (connect theta n) (inst (renameN n) t) = map theta (vars t).
Proof.
  unfold inventory. rewrite renameN_vars. generalize (vars t).
  induction l as [|x l IH]; [reflexivity|].
  simpl. unfold take at 1. now rewrite connect_at, IH.
Qed.

Definition indexed_copies (labels:list nat) (quota:nat -> nat) :=
  flat_map (fun x => repeat x (quota x)) labels.

Lemma copies_support labels quota y :
  In y (indexed_copies labels quota) -> In y labels.
Proof.
  unfold indexed_copies. rewrite in_flat_map.
  intros [x [I H]]. apply repeat_spec in H. now subst y.
Qed.

Lemma copies_count labels quota y : NoDup labels -> In y labels ->
  count_occ Nat.eq_dec (indexed_copies labels quota) y = quota y.
Proof.
  intros ND. induction ND as [|x labels Out ND IH]; [contradiction|].
  change (In y (x::labels) ->
    count_occ Nat.eq_dec (repeat x (quota x) ++ indexed_copies labels quota) y = quota y).
  rewrite count_occ_app. destruct (Nat.eq_dec y x) as [->|N].
  - intros _. rewrite count_occ_repeat_eq by reflexivity.
    assert (A:~ In x (indexed_copies labels quota))
      by (intro H; apply Out; eapply copies_support; eauto).
    apply (count_occ_not_In Nat.eq_dec) in A. lia.
  - intros [E|I]; [congruence|]. rewrite count_occ_repeat_neq by exact N. now apply IH.
Qed.

Definition copies_for (l:tree) (quota:nat -> nat) :=
  indexed_copies (nodup Nat.eq_dec (vars l)) quota.

Lemma copies_for_count l quota :
  (forall x, ~ In x (vars l) -> quota x=0) ->
  forall x, count_occ Nat.eq_dec (copies_for l quota) x = quota x.
Proof.
  intros H x. destruct (in_dec Nat.eq_dec x (vars l)) as [I|O].
  - apply copies_count; [apply NoDup_nodup|now apply nodup_In].
  - rewrite H by exact O. apply (proj1 (count_occ_not_In _ _ _)).
    intro E. apply O, (proj1 (nodup_In Nat.eq_dec _ _)).
    eapply copies_support; exact E.
Qed.

Definition max_quota l r x := Nat.max (occ l x) (occ r x).
Definition stock_labels l r := copies_for l (max_quota l r).
Definition spare_labels l r p :=
  copies_for l (fun x => max_quota l r x - occ p x).

Lemma outside_max l r (G:good_rule l r) x :
  ~ In x (vars l) -> max_quota l r x=0.
Proof.
  intro A. assert (B:~ In x (vars r)) by (intro H; apply A, (proj2 G); auto).
  apply (count_occ_not_In Nat.eq_dec) in A,B. unfold max_quota,occ. lia.
Qed.

Theorem max_copy_counts l r (G:good_rule l r) x :
  count_occ Nat.eq_dec (stock_labels l r) x = Nat.max (occ l x) (occ r x) /\
  count_occ Nat.eq_dec (spare_labels l r l) x = occ r x - occ l x /\
  count_occ Nat.eq_dec (spare_labels l r r) x = occ l x - occ r x.
Proof.
  assert (C:forall p, count_occ Nat.eq_dec (spare_labels l r p) x =
                    max_quota l r x - occ p x).
  { intro p. unfold spare_labels. apply (copies_for_count l (fun y=>max_quota l r y - occ p y)).
    intros y H. rewrite (outside_max l r G y H). reflexivity. }
  split; [apply (copies_for_count l (max_quota l r)), outside_max; exact G|].
  rewrite !C. unfold max_quota. lia.
Qed.

Theorem split_stock_labels l r (G:good_rule l r) :
  Permutation (stock_labels l r) (vars l ++ spare_labels l r l) /\
  Permutation (stock_labels l r) (vars r ++ spare_labels l r r).
Proof.
  split; apply (proj2 (Permutation_count_occ Nat.eq_dec _ _)); intro x;
    rewrite count_occ_app; destruct (max_copy_counts l r G x) as [S [A B]];
    unfold occ in *; lia.
Qed.

Theorem realize_stock l r (G:good_rule l r) theta n :
  let common := map theta (stock_labels l r) in
  Permutation common
    (inventory (connect theta n) (inst (renameN n) l) ++ map theta (spare_labels l r l)) /\
  Permutation common
    (inventory (connect theta n) (inst (renameN n) r) ++ map theta (spare_labels l r r)).
Proof.
  destruct (split_stock_labels l r G) as [L R].
  intros common. rewrite !renameN_inventory, <- !map_app.
  split;apply Permutation_map;auto.
Qed.

Lemma shifted_bound theta n t x :
  In x (vars (inst (renameN n) t)) -> exists y, connect theta n x = Some y.
Proof.
  rewrite renameN_vars, in_map_iff. intros [y [<- _]].
  exists (theta y). apply connect_at.
Qed.

Theorem make_stock_exact l r K (theta:subst) :
  good_rule l r ->
  exists (n z:nat) (b:table) (stock lu ru:list tree),
    let p:=inst (renameN n) l in let q:=inst (renameN n) r in
    inst (read b) p=inst theta l /\ inst (read b) q=inst theta r /\
    (forall x, In x (vars p) \/ In x (vars q) -> exists t, b x=Some t) /\
    (forall x, In x (outside K) \/ (exists t, In t stock /\ In x (vars t)) -> b x=None) /\
    ~In z (outside K) /\ ~In z (vars p) /\ ~In z (vars q) /\
    (forall t,In t stock -> ~In z (vars t)) /\
    Permutation stock (inventory b p ++ lu) /\
    Permutation stock (inventory b q ++ ru) /\
    stock = map theta (stock_labels l r) /\
    lu = map theta (spare_labels l r l) /\
    ru = map theta (spare_labels l r r).
Proof.
  intro G. set (stock:=map theta (stock_labels l r)).
  destruct (finite_names (outside K ++ flat_map vars stock)) as [z Z].
  assert (bound:forall x, In x (outside K) \/
         (exists t, In t stock /\ In x (vars t)) -> x < z).
  { intros x H. apply Z. now rewrite in_app_iff, in_flat_map. }
  assert (away:forall t, ~ In z (vars (inst (renameN (S z)) t))).
  { intro t. rewrite renameN_vars, in_map_iff. intros [x [X _]]. lia. }
  exists (S z), z, (connect theta (S z)), stock,
    (map theta (spare_labels l r l)), (map theta (spare_labels l r r)).
  cbv zeta. rewrite !renameN_inst. split;[reflexivity|]. split;[reflexivity|].
  split;[intros x [L|R]; eapply shifted_bound; eassumption|].
  split.
  - intros x H. specialize (bound _ H).
    unfold connect. rewrite (proj2 (Nat.leb_gt (S z) x) ltac:(lia)). reflexivity.
  - split;[intro H;specialize (bound z (or_introl H));lia|].
    split;[apply away|]. split;[apply away|]. split.
    + intros t I T. specialize (bound z (or_intror (ex_intro _ t (conj I T)))). lia.
    + destruct (realize_stock l r G theta (S z)) as [PL PR].
      split; [exact PL|]. split; [exact PR|]. repeat split.
Qed.
