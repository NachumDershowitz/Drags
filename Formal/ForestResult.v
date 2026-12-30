(* Section 8. Products with spare components.
   A forest traversal accounts for the entire carrier. In particular, the
   root list is required to account for the actual residual multiplicities.
   The traversal is over named vertices with ordered successor lists. *)
From Coq Require Import Arith List Lia Sorting.Permutation.
Require Import Terms TermsForward.
Require Sums.
Import TermDrag NamedTrees ListNotations.
Set Implicit Arguments.

Definition forest_encoded (G:W.Drag) (f:forest) (h:list nat) :=
 exists l, views (shape G) f h l /\ Permutation l (W.names G) /\
    NoDup (W.names G) /\
    forall v, In v (W.names G) -> W.roots G v = indicator h v.

(* The output traversal and the charge law determine the root list.
   All heads, including those of unused summands, count here. *)
Lemma forest_result A f h l w g hs k :
 views A f h l -> NoDup l -> W.valid (graph A h l) w ->
 views (shape (W.wired (graph A h l) w)) g hs k ->
 Permutation k (filter (W.keep w) l) ->
 forest_encoded (W.wired (graph A h l) w) g hs.
Proof.
  intros F D C M P. set (d:=graph A h l) in *.
  exists k. split; auto. split; auto. split; [now apply NoDup_filter|].
  intros v V. apply W.alive in V as [L N].
  pose proof (successor_count v (forest_ok F D) (proj1 C) N) as Y.
  pose proof (rooted_balance A h v D (proj2 (balance A) _ _ _ F) L) as X.
  assert (Q:Permutation (hs ++ W.heads (W.wired d w)) (filter (W.keep w) l)).
  { unfold W.heads. simpl. apply Permutation_trans with (hs++flat_map (W.exits (W.wired d w)) k).
    - apply Permutation_app_head. apply Permutation_flat_map; now apply Permutation_sym.
    - eapply Permutation_trans; [exact (proj2 (balance _) _ _ _ M)|exact P]. }
  pose proof (rooted_balance (shape (W.wired d w)) hs v (NoDup_filter (W.keep w) D) Q
    (proj2 (W.alive d w v) (conj L N))) as Z.
  destruct C as [_ K]. specialize (K v).
  change (W.pred d v + W.roots d v = 1) in X.
  change (W.pred (W.wired d w) v + indicator hs v = 1) in Z.
  change (W.roots d v - W.load d w v = indicator hs v). fold d in Y. lia.
Qed.

Lemma forest_well_formed G f h : forest_encoded G f h -> Sg.graph_ok G.
Proof.
 intros (l&V&P&D&R). constructor; [exact D| |].
 - intros x y X Y. apply (Permutation_in y P).
   apply (Permutation_in y (proj2 (balance _) _ _ _ V)).
   apply in_app_iff. right. apply in_flat_map. exists x.
   split;[exact (Permutation_in x (Permutation_sym P) X)|exact Y].
 - intros x a X L. exact (proj1 (proj2 (leaves _) _ _ _ V x a
       (Permutation_in x (Permutation_sym P) X) L)).
Qed.

Lemma forest_deg G f h : forest_encoded G f h ->
 forall x, Sg.live G x -> Sums.deg G x=1.
Proof.
 intros (l&V&P&D&R) x X.
 assert (Q:Permutation (h ++ W.heads G) (W.names G)).
 { eapply Permutation_trans with (h ++ flat_map (W.exits G) l).
   - apply Permutation_app_head. apply Permutation_flat_map; now apply Permutation_sym.
   - eapply Permutation_trans; [exact (proj2 (balance _) _ _ _ V)|exact P]. }
 unfold Sums.deg, Sg.roots. rewrite (R x X),Nat.add_comm.
 exact (rooted_balance (shape G) h x D Q X).
Qed.

Lemma singleton_encoded G t i : encoded G t i -> forest_encoded G (join t empty) [i].
Proof.
 intros (l&V&P&D&R). exists (l++[]). split;[constructor;[exact V|constructor]|].
 now rewrite app_nil_r.
Qed.

Lemma forest_read G t f i h :
 forest_encoded G (join t f) (i::h) -> read_graph G i t.
Proof.
 intros (l&V&P&D&R). inversion V;subst. eexists;split;[eassumption|].
 intros y Y. apply (Permutation_in y P). apply in_app_iff;auto.
Qed.

(* A named node admits at most one finite reading, regardless of the size
   of the ambient graph. Use the sum of the two tour lengths as fuel. *)
Lemma read_unique G i s t : read_graph G i s -> read_graph G i t -> s=t.
Proof.
 intros [l [V _]] [k [U _]].
 pose proof (proj1 (proj1 (enough G) _ _ _ V (length l+length k) ltac:(lia))).
 pose proof (proj1 (proj1 (enough G) _ _ _ U (length l+length k) ltac:(lia))).
 congruence.
Qed.

Lemma forest_read_exact G t f i h :
 forest_encoded G (join t f) (i::h) -> forall q, read_graph G i q <-> q=t.
Proof.
 intros E q;split; [intros A;eapply read_unique;[exact A|exact (forest_read E)]|].
 intros ->. exact (forest_read E).
Qed.

Lemma view_accessible G t i l :
 view (shape G) t i l -> incl l (W.names G) ->
 forall x, In x l <-> x=i \/ path G i x.
Proof.
 intros V S x. split;[exact (proj1 (reach G) _ _ _ V S x)|].
 assert (closed:forall a b, In a l -> In b (W.exits G a) -> In b l).
 { intros a b A B. apply (Permutation_in b (proj1 (balance _) _ _ _ V)).
   right. apply in_flat_map;exists a;auto. }
 assert (follow:forall a b, path G a b -> In a l -> In b l).
 { intros a b H;induction H; eauto. }
 intros [->|H];eauto using contains.
Qed.

(* Each component is an actual summand in the sense of Sums.union.
   Its roots are inherited unchanged. *)
Definition disjoint_forest_sum (D E G:W.Drag) :=
 Sums.union D E G /\ W.union_data D E G /\
 (forall x,Sg.live D x -> ~Sg.live E x) /\
 (forall x,Sg.live D x -> W.roots G x=W.roots D x) /\
 (forall x,Sg.live E x -> W.roots G x=W.roots E x).

Lemma forest_split G t f i h :
 forest_encoded G (join t f) (i::h) ->
 exists D E, encoded D t i /\ forest_encoded E f h /\
   disjoint_forest_sum D E G /\
   (forall x, Sg.live D x <-> x=i \/ path G i x).
Proof.
 intro W0. destruct W0 as (v&V&P&N&R).
 inversion V as [|t' i' l f' h' k X Y];subst.
 pose proof (Permutation_NoDup (Permutation_sym P) N) as ND.
 apply nd_parts in ND as [L [K Z]].
 set (D:=graph (shape G) [i] l). set (E:=graph (shape G) h k).
 assert (T:encoded D t i) by (apply unit_tree;assumption).
 assert (F:forest_encoded E f h).
 { exists k. split; [exact Y|]. split; auto. }
 assert (all:forall x,Sg.live G x <-> Sg.live D x \/ Sg.live E x).
 { intro x. change (In x (W.names G) <-> In x l \/ In x k).
   rewrite <- in_app_iff. split; eauto using Permutation_in,Permutation_sym. }
 assert (Sub:incl l (W.names G)).
 { intros y J. apply (Permutation_in y P),in_app_iff;auto. }
 assert (W1:forest_encoded G (join t f) (i::h)).
 { exists (l++k). auto. }
 assert (U:Sums.union D E G).
 { split;[|split;[|exact all]].
   - intros x A. assert (B:Sg.live G x) by (apply all;auto).
     split;[exact B|]. split;[reflexivity|]. split;[reflexivity|].
     rewrite (forest_deg (singleton_encoded T) x A),(forest_deg W1 x B);auto.
   - intros x A. assert (B:Sg.live G x) by (apply all;auto).
     split;[exact B|]. split;[reflexivity|]. split;[reflexivity|].
     rewrite (forest_deg F x A),(forest_deg W1 x B);auto. }
 exists D,E. split;[exact T|]. split;[exact F|]. split;[|exact (view_accessible X Sub)].
 split;[exact U|]. split;[exact (Sums.join_data U)|].
 split;[exact Z|]. split.
 - intros x A. rewrite (R x (Sub _ A)).
   assert (H:~In x h) by (intro B;apply (Z x A);exact (hsubset Y x B)).
   change (indicator (i::h) x=indicator [i] x). unfold indicator.
   destruct in_dec, in_dec; simpl in *;tauto.
 - intros x A. rewrite (R x (proj2 (all x) (or_intror A))).
   assert (H:i<>x) by (intro B;subst;apply (Z x (contains X) A)).
   change (indicator (i::h) x=indicator h x). unfold indicator.
   destruct in_dec, in_dec; simpl in *;tauto.
Qed.

(* Recover each copy, preserving its address. Empty forests have no
   vertices. At every nonempty stage both summands are disjoint. *)
Fixpoint disjoint_tree_sum (ts:list tree) (h:list nat) (G:W.Drag) : Prop :=
 match ts,h with
 | [],[] => W.names G=[]
 | t::us,i::hs => exists D E, encoded D t i /\ disjoint_forest_sum D E G /\
     disjoint_tree_sum us hs E
 | _,_ => False
 end.

Theorem forest_sum G ts h :
 forest_encoded G (kids ts) h -> disjoint_tree_sum ts h G.
Proof.
 revert G h. induction ts as [|t ts IH]; intros G h E.
 - destruct E as (l&V&P&_). inversion V;subst. simpl.
   now apply Permutation_nil.
 - destruct h as [|i h].
   + destruct E as (l&V&_). inversion V.
   + destruct (forest_split E) as (D&U&X&Y&Z&_).
     exists D,U;split;[exact X|]. split;[exact Z|apply IH;auto].
Qed.

