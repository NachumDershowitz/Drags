(* Lemma 48. The quotient board and preservation of sharing. *)
From Coq Require Import List Arith Lia Bool.
Require Import Sharing.
Import ListNotations.
Set Implicit Arguments.

Definition quotient_board (G:graph) (W:board) : board :=
  fun x => if in_dec Nat.eq_dec x (verts (normal G))
           then option_map (rep G) (W x) else None.
Lemma projected_wire G W x :
  live (normal G) x -> quotient_board G W x = option_map (rep G) (W x).
Proof. intro X. unfold quotient_board. destruct (in_dec _ _ _); tauto. Qed.
Lemma quotient_typed G W (g:graph_ok G) (w:Wiring.valid G W) :
  Wiring.legal (normal G) (quotient_board G W).
Proof.
  intros x y E. unfold quotient_board in E.
  destruct (in_dec _ _ _) as [X|]; [|discriminate].
  destruct (W x) as [s|] eqn:D; inversion E; subst.
  destruct (Wiring.typed (proj1 w) x D) as [_ [S Y]].
  split; [exact X|]. split; [exact S|apply rep_live; auto].
Qed.

Section Strong.
Context {G:graph} {W:board}.
Hypotheses (g:graph_ok G) (w:Wiring.valid G W) (sc:strong G W).
Let Q := quotient_board G W.
Lemma edge_projects x y : W x = Some y -> Q (rep G x) = Some (rep G y).
Proof.
  intro D. destruct (Wiring.typed (proj1 w) x D) as (X & _ & Y).
  unfold Q. rewrite (projected_wire G W _ (rep_live g x X)).
  destruct (bisim_step (rep_bisim g x X)) as (_ & Z & E & _).
  pose proof (proj1 (proj1 sc) x _ X Z E) as K.
  unfold keep, Wiring.keep in K. rewrite D in K.
  destruct (W (rep G x)) as [u|] eqn:F; [|discriminate].
  simpl. f_equal. apply rep_same. apply (proj2 sc _ _ _ _ Z X (eq_sym E) F D).
Qed.
Lemma edge_lifts x y :
  live G x -> Q (rep G x)=Some y ->
  exists t, W x = Some t /\ rep G t=y.
Proof.
  intros X E. destruct (W x) as [v|] eqn:F.
  - exists v. split; auto. pose proof (edge_projects F). congruence.
  - destruct (bisim_step (rep_bisim g x X)) as (_ & Z & L & _).
    pose proof (proj1 (proj1 sc) x _ X Z L) as K.
    unfold Q in E. rewrite (projected_wire G W _ (rep_live g x X)) in E.
    unfold keep,Wiring.keep in K. rewrite F in K.
    destruct (W (rep G x)); discriminate.
Qed.
Lemma reach_lifts y z : Wiring.reaches Q y z ->
  forall x, live G x -> rep G x=y ->
       exists v, Wiring.reaches W x v /\ rep G v=z.
Proof.
  induction 1 as [y z F|y u z F T IH]; intros x X E; subst y.
  - destruct (edge_lifts x X F) as [t [D <-]]. exists t. split; auto using Wiring.hit.
  - destruct (edge_lifts x X F) as [t [D K]].
    destruct (Wiring.typed (proj1 w) x D) as [_ [_ Y]].
    destruct (IH t Y K) as [v [A B]]. exists v. split; eauto using Wiring.hop.
Qed.
Lemma decreases_long x z : Wiring.reaches W x z ->
  remainder G W z < remainder G W x.
Proof.
  induction 1.
  - eapply remainder_decreases; eauto.
  - eapply Nat.lt_trans; [eassumption|]. eapply remainder_decreases; eauto.
Qed.
Lemma cycle_impossible n x : remainder G W x < n ->
  live G x -> ~ Wiring.reaches Q (rep G x) (rep G x).
Proof.
  revert x. induction n; intros x T X F; [lia|].
  destruct (reach_lifts F x X eq_refl) as (v & D & R).
  pose proof (decreases_long D) as de.
  apply (IHn v); [lia| |now rewrite R].
  clear -w D. induction D.
  - exact (proj2 (proj2 (Wiring.typed (proj1 w) x H))).
  - exact IHD.
Qed.
Lemma quotient_chain : Wiring.chain_ok (normal G) Q.
Proof.
  pose proof (quotient_typed g w) as A.
  constructor; [exact A|]. intros x E.
  destruct (Wiring.split_reach E) as (t & D & _).
  pose proof (proj1 (A x _ D)) as X.
  destruct (proj1 (normal_live G x) X) as [L K].
  apply (@cycle_impossible (S (remainder G W x)) x); auto.
  now rewrite K.
Qed.
End Strong.


Lemma sum_mono L f k : (forall x, In x L -> f x <= k x) ->
  Wiring.vsum L f <= Wiring.vsum L k.
Proof.
  intro H. induction L as [|x l IH]; simpl; [lia|].
  apply Nat.add_le_mono; [apply H; simpl; auto|].
  apply IH. intros y Y. apply H. simpl. auto.
Qed.
Lemma sum_member L f x : In x L -> f x <= Wiring.vsum L f.
Proof.
  induction L as [|y l IH]; simpl; [tauto|].
  intros [<-|I]; [lia|specialize (IH I); lia].
Qed.
Lemma sum_flat L (F:nat -> list nat) f :
  Wiring.vsum (flat_map F L) f = Wiring.vsum L (fun y => Wiring.vsum (F y) f).
Proof. induction L; simpl; auto. rewrite vsum_plus, IHL. auto. Qed.
Definition unit (b:bool) := if b then 1 else 0.
Lemma head_live G (g:graph_ok G) x :
  In x (Wiring.heads G) -> live G x.
Proof.
  intro X. apply in_flat_map in X. destruct X as (u & U & V).
  eapply closed_args; eauto.
Qed.

Section Capacity.
Context {G:graph} {W:board}.
Hypotheses (g:graph_ok G) (w:Wiring.valid G W) (sc:strong G W).
Let Q := quotient_board G W.

Lemma quotient_fewer v :
  Wiring.load (normal G) Q v <=
    Wiring.vsum (Wiring.heads G)
       (fun x => unit (Wiring.anc (normal G) Q v (rep G x))).
Proof.
  unfold Wiring.load. rewrite <- sum_edges.
  unfold Wiring.heads. rewrite !sum_flat.
  change (Wiring.vsum (filter (fun x => rep G x =? x) (verts G))
          (fun x=>Wiring.vsum (map (rep G) (args G x))
             (fun y=>unit (Wiring.anc (normal G) Q v y))) <=
          Wiring.vsum (verts G) (fun x=>Wiring.vsum (args G x)
             (fun y=>unit (Wiring.anc (normal G) Q v (rep G y))))).
  rewrite vsum_filter. apply sum_mono. intros x X.
  destruct (rep G x =? x); [rewrite vsum_map; auto|lia].
Qed.
Lemma projected_load v x : live G x ->
    unit (Wiring.anc (normal G) Q v (rep G x)) <=
    Wiring.vsum (verts G)
       (fun u => if rep G u =? v then unit (Wiring.anc G W u x) else 0).
Proof.
  intro X. destruct (Wiring.anc (normal G) Q v (rep G x)) eqn:A; [|apply Nat.le_0_l].
  apply (Wiring.anc_iff _ _ (quotient_chain g w sc)) in A.
  destruct (reach_lifts g w sc A x X eq_refl) as (y & B & E).
  assert (L:live G y).
  { clear -w B. induction B; [exact (proj2 (proj2 (Wiring.typed (proj1 w) x H)))|auto]. }
  eapply Nat.le_trans; [|exact (sum_member (verts G) _ y L)].
  cbv beta.
  rewrite E, Nat.eqb_refl, (proj2 (Wiring.anc_iff _ _ (proj1 w)) B). auto.
Qed.
Theorem quotient_valid : Wiring.valid (normal G) Q.
Proof.
  split; [apply quotient_chain; auto|]. intro v.
  eapply Nat.le_trans; [apply quotient_fewer|].
  eapply Nat.le_trans; [apply sum_mono; intros x X; apply projected_load; now apply head_live|].
  rewrite vsum_swap. apply sum_mono.
  intros u U. destruct (rep G u =? v) eqn:E.
  - unfold unit. rewrite sum_edges. exact ((proj2 w) u).
  - rewrite Wiring.vsum_zero. lia.
Qed.
End Capacity.


Lemma quotient_coherent G W (g:graph_ok G) (w:Wiring.valid G W) (sc:strong G W) :
  coherent (normal G) (quotient_board G W).
Proof.
  set (Q:=quotient_board G W).
  pose proof (quotient_valid g w sc) as ok.
  assert (unique:forall x y, live (normal G) x -> live (normal G) y ->
       label (normal G) x=label (normal G) y -> keep Q x=false -> x=y).
  { intros x y X Y E D. unfold keep,Wiring.keep in D.
    destruct (Q x) as [t|] eqn:T; [|discriminate].
    destruct (Wiring.typed (proj1 ok) x T) as (_ & [a A] & _).
    apply (normal_minimal g). apply (sprouts_match (normal_ok g) (normal_ok g) x y (a:=a)); auto.
    rewrite <- E. exact A. }
  split.
  - intros x y X Y E. destruct (keep Q x) eqn:A.
    + destruct (keep Q y) eqn:B; auto. pose proof (unique y x Y X (eq_sym E) B).
      subst. congruence.
    + rewrite <- (unique x y X Y E A). auto.
  - intros x y X Y E D F. rewrite <- (unique x y X Y E D).
    apply bisim_refl.
    + apply output_ok; [now apply normal_ok|exact ok].
    + apply Wiring.rho_in; [exact (proj1 ok)|auto].
Qed.
Lemma matches_quotient G W (g:graph_ok G) (w:Wiring.valid G W) (sc:strong G W) :
  matches G (normal G) W (quotient_board G W).
Proof.
  intros x t X T.
  destruct (Wiring.typed (proj1 w) x T) as (_ & _ & Y).
  exists (rep G x),(rep G t). repeat split.
  - now apply rep_live.
  - exact (proj1 (proj2 (proj2 (bisim_step (bisim_projection g x X))))).
  - apply (edge_projects g w sc x T).
  - now apply bisim_projection.
Qed.
Lemma quotient_labels G W (g:graph_ok G) (w:Wiring.valid G W) (sc:strong G W) :
  same_labels G (normal G) W (quotient_board G W).
Proof.
  intro a. split.
  - apply (sends_bound (matches_quotient g w sc)).
  - intros (x & X & L & A). exists x.
    split; [now apply normal_live in X; destruct X|].
    split; [exact L|]. unfold keep,Wiring.keep in *.
    rewrite projected_wire in A by exact X. destruct (W x); auto.
Qed.


(* An indexed edge is the source and position. If two edges entering
   bound sprouts project to the same pair, the sources must already
   be identical. This allows all other kinds of sharing. *)
Definition no_identification G W :=
  forall x y i z t, live G x -> live G y ->
    nth_error (args G x) i = Some z -> nth_error (args G y) i = Some t ->
    keep W z = false -> keep W t = false ->
    rep G x = rep G y -> x=y.
Lemma all_index (R:relation) l k (A:Forall2 R l k) i x :
  nth_error l i=Some x -> exists y, nth_error k i=Some y /\ R x y.
Proof.
  revert i. induction A; intros [|i] E; simpl in *; try discriminate.
  - inversion E; subst. eauto.
  - apply IHA; auto.
Qed.
Lemma charged_source_fixed G W (g:graph_ok G) (f:full G W)
    (no:no_identification G W) x z :
    live G x -> In z (args G x) -> keep W z=false -> rep G x=x.
Proof.
  intros X Z K. apply In_nth_error in Z. destruct Z as [i A].
  destruct (bisim_step (rep_bisim g x X)) as (_ & Y & _ & B).
  destruct (all_index B i A) as (t & C & D).
  destruct (bisim_step D) as (V & U & L & _).
  symmetry. eapply (no x (rep G x) i z t); auto.
  - now rewrite <- (f z t V U L).
  - now apply rep_same,rep_bisim.
Qed.

Lemma quotient_debits G W (g:graph_ok G) (w:Wiring.valid G W)
    (s:strong G W) (no:no_identification G W) :
    same_charges G (normal G) W (quotient_board G W).
Proof.
  set (Q:=quotient_board G W).
  pose proof (quotient_valid g w s) as u.
  pose proof (quotient_coherent g w s) as F.
  pose proof (quotient_labels g w s) as m.
  pose proof (matching_lift (normal_ok g) w u (proj1 s) F m (matches_quotient g w s)) as L.
  intros p q A. rewrite (debit_edges W p g), (debit_edges Q q (normal_ok g)).
  unfold verts at 2. simpl.
  rewrite vsum_filter. apply Wiring.vsum_ext. intros x X.
  destruct (rep G x =? x) eqn:K.
  - rewrite vsum_map. apply Wiring.vsum_ext. intros y Y.
    pose proof (closed_args g x y X Y) as B.
    pose proof (bisim_projection g y B) as D.
    destruct (bisim_step D) as (_ & Z & E & _).
    rewrite (keep_agrees (proj1 (proj1 s)) (proj1 F) m _ _ B Z E).
    rewrite (A _ _ (L _ _ D)). reflexivity.
  - transitivity (Wiring.vsum (args G x) (fun _=>0)); [|apply Wiring.vsum_zero].
    apply Wiring.vsum_ext. intros y Y. destruct (keep W y) eqn:Y'; auto.
    apply Nat.eqb_neq in K. exfalso. apply K.
    exact (charged_source_fixed g (proj1 (proj1 s)) no x y X Y Y').
Qed.


Theorem Lemma48 a G W (good:Wiring.Good a G) (valid:Wiring.valid G W)
      (s:strong G W) :
   Wiring.valid (normal G) (quotient_board G W) /\
   coherent (normal G) (quotient_board G W) /\
   (no_identification G W ->
    equimorphic (normal (output G W))
        (normal (output (normal G) (quotient_board G W)))).
Proof.
  pose proof (wf_from_signature good) as g.
  pose proof (quotient_valid g valid s) as u.
  pose proof (quotient_coherent g valid s) as F.
  split; [exact u|]. split; [exact F|]. intro no.
  apply (proj1 (sharing_iff_normal (output_ok g valid) (output_ok (normal_ok g) u))).
  exact (Lemma49_sharing good (normal_signature good) valid u (proj1 s) F
          (quotient_labels g valid s) (normal_sharing g)
          (or_intror (matches_quotient g valid s)) (quotient_debits g valid s no)).
Qed.


(* Two supporting equivalences from Sections 3.1 and 4.4. *)
From Coq Require Import Sorting.Permutation.
Definition preimage (l:list nat) (f:nat->nat) y :=
  match find (fun x=>f x=?y) l with Some x=>x | None=>0 end.
Lemma preimage_at (l:list nat) (f:nat->nat) :
  NoDup (map f l) -> forall x, In x l -> preimage l f (f x)=x.
Proof.
  induction l as [|a l IH]; intros H x X; [contradiction|].
  inversion H as [|? ? N T];subst. unfold preimage at 1. simpl.
  destruct X as [<-|X].
  - now rewrite Nat.eqb_refl.
  - destruct (f a=?f x) eqn:E.
    + apply Nat.eqb_eq in E. exfalso. apply N. rewrite E. apply in_map;auto.
    + exact (IH T x X).
Qed.
Theorem equimorphic_refl G : equimorphic G G.
Proof.
  exists (fun x=>x). split.
  - rewrite map_id. auto.
  - intros x X. rewrite map_id. auto.
Qed.
Theorem equimorphic_sym G H (g:graph_ok G) (h:graph_ok H) :
    equimorphic G H -> equimorphic H G.
Proof.
  intros [f [P E]]. set (i:=preimage (verts G) f).
  assert (K:forall x,live G x -> i (f x)=x).
  { apply preimage_at. eapply Permutation_NoDup; [apply Permutation_sym;exact P|exact (once h)]. }
  exists i. split.
  - eapply Permutation_trans; [apply Permutation_map;apply Permutation_sym;exact P|].
    rewrite map_map. rewrite (map_ext_in (fun x=>i (f x)) (fun x=>x) (verts G) K), map_id. auto.
  - intros y Y. pose proof (Permutation_in y (Permutation_sym P) Y) as J.
    apply in_map_iff in J. destruct J as (x & <- & X).
    rewrite (K x X). destruct (E x X) as (L & R & A). split;auto. split;auto.
    rewrite <-A,map_map. rewrite <- (map_id (args G x)) at 2.
    apply map_ext_in. intros z Z. apply K. exact (closed_args g x z X Z).
Qed.
Theorem equimorphic_trans G H I (g:graph_ok G) :
   equimorphic G H -> equimorphic H I -> equimorphic G I.
Proof.
  intros [f F] [i [Q L]]. exists (fun x=>i (f x)). split.
  - rewrite <-map_map. eapply Permutation_trans; [apply Permutation_map;exact (proj1 F)|auto].
  - intros x X. pose proof (proj1 (proj2 (bisim_step (equimorphism_rel F g x X)))) as U.
    destruct (proj2 F x X) as [A [B C]], (L _ U) as [E [J K]].
    rewrite <-map_map,C,K. intuition congruence.
Qed.

Definition erased G := Graph (verts G) (label G) (args G) (fun _=>0).
Lemma erasure_ok G (g:graph_ok G) : graph_ok (erased G).
Proof. constructor; [exact (once g)|exact (closed_args g)|exact (leaf g)]. Qed.
Lemma erasure_min G (g:minimal G) : minimal (erased G).
Proof. exact g. Qed.
Lemma erase_sharing G H : equal_values G H <-> sharing (erased G) (erased H).
Proof.
  split; [intros V;split;[exact V|]|intros [V _];exact V].
  intros p q _. assert (Z:forall D r,mass (erased D) r=0).
  { intros D r. transitivity (Wiring.vsum (verts D) (fun _=>0)).
    - apply Wiring.vsum_ext. intros x X. destruct (r x);reflexivity.
    - apply Wiring.vsum_zero. }
  now rewrite !Z.
Qed.
Lemma values_trans G H K : equal_values G H -> equal_values H K -> equal_values G K.
Proof.
  intros [S T] [U V]. split; intros x X.
  - destruct (S x X) as [y Y]. destruct (U y (proj1 (proj2 (bisim_step Y)))) as [z Z].
    exists z. eapply bisim_trans;eauto.
  - destruct (V x X) as [y Y]. destruct (T y (proj1 (bisim_step Y))) as [z Z].
    exists z. eapply bisim_trans;eauto.
Qed.
Theorem values_iff_erased_normal G H (g:graph_ok G) (h:graph_ok H) :
   equal_values G H <-> equimorphic (erased (normal G)) (erased (normal H)).
Proof.
  pose proof (proj1 (normal_sharing g)) as G1.
  pose proof (proj1 (normal_sharing h)) as H1.
  pose proof (proj1 (sharing_sym (normal_sharing g))) as G2.
  pose proof (proj1 (sharing_sym (normal_sharing h))) as H2.
  split; intro E.
  - apply minimal_equimorphic; auto using erasure_ok,normal_ok,erasure_min,normal_minimal.
    apply erase_sharing. exact (values_trans G2 (values_trans E H1)).
  - apply (values_trans G1). eapply values_trans; [|exact H2].
    apply erase_sharing. exact (Prop13_equimorphism (erasure_ok (normal_ok g)) E).
Qed.
