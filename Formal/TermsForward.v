(* Named ordered forests and the interface to structural wiring. *)
From Coq Require Import Arith List Lia Sorting.Permutation Bool.
Require Import Terms.
Import ListNotations TermDrag.
Module NamedTrees.
Set Implicit Arguments.

Record cells := Cells {
  mark : nat -> nat + nat;
  sons : nat -> list nat
}.
Definition shape (G:W.Drag) := Cells (W.lbl G) (W.exits G).
Inductive view (A:cells) : tree -> nat -> list nat -> Prop :=
| leaf : forall x i, mark A i = inr x -> sons A i=[] -> view A (spr x) i [i]
| branch : forall a i f h l, mark A i = inl a -> sons A i=h ->
   views A f h l -> view A (op a f) i (i::l)
with views (A:cells) : forest -> list nat -> list nat -> Prop :=
| no_trees : views A empty [] []
| more : forall t i l f h k, view A t i l -> views A f h k ->
  views A (join t f) (i::h) (l++k).
Scheme view_ind' := Induction for view Sort Prop
with views_ind' := Induction for views Sort Prop.
Combined Scheme two_ind from view_ind',views_ind'.

Definition agree_on (A B:cells) (l:list nat) :=
  forall i, In i l -> mark A i=mark B i /\ sons A i=sons B i.

Lemma transport A B :
 (forall t i l, view A t i l -> agree_on A B l -> view B t i l) /\
 (forall f h k, views A f h k -> agree_on A B k -> views B f h k).
Proof.
  apply two_ind.
  - intros x i M S E. destruct (E i (or_introl eq_refl)). constructor; congruence.
  - intros a i f h l M S F IH E. destruct (E i (or_introl eq_refl)).
    eapply branch with (h:=h); try congruence. apply IH; intros j J; apply E; now right.
  - constructor.
  - intros t i l f h k V IH F J E. constructor.
    + apply IH. intros u U. apply E,in_app_iff; auto.
    + apply J. intros u U. apply E,in_app_iff; auto.
Qed.

(* Allocate distinct addresses consecutively. *)
Definition merge (n:nat) (A B:cells) :=
 Cells (fun i => if i <? n then mark A i else mark B i)
       (fun i => if i <? n then sons A i else sons B i).
Definition point i (l:nat+nat) (k:list nat) (A:cells) :=
 Cells (fun j => if i =? j then l else mark A j)
       (fun j => if i =? j then k else sons A j).
Definition nothing := Cells (fun _ => inl 0) (fun _ => []).
Lemma allocate :
  (forall t n, exists A i k, view A t i (seq n k)) /\
  (forall f n, exists A h k, views A f h (seq n k)).
Proof.
  apply tf_ind.
  - intros x n. exists (point n (inr x) [] nothing), n, 1.
    constructor; simpl; now rewrite Nat.eqb_refl.
  - intros a f IH n. destruct (IH (S n)) as (A&h&k&P).
    exists (point n (inl a) h A), n, (S k). simpl.
    apply branch with (h:=h); simpl; try now rewrite Nat.eqb_refl.
    eapply (proj2 (transport _ _)); [exact P|].
    intros i I. apply in_seq in I. simpl. rewrite (proj2 (Nat.eqb_neq n i) ltac:(lia)). auto.
  - intro n. exists nothing,[],0. constructor.
  - intros t IH f JH n. destruct (IH n) as (A&i&k&L).
    destruct (JH (n+k)) as (B&h&m&R).
    exists (merge (n+k) A B),(i::h),(k+m). rewrite seq_app. constructor.
    + eapply (proj1 (transport _ _)); [exact L|].
      intros j J. apply in_seq in J. simpl.
      rewrite (proj2 (Nat.ltb_lt j (n+k)) ltac:(lia)); auto.
    + eapply (proj2 (transport _ _)); [exact R|].
      intros j J. apply in_seq in J. simpl.
      rewrite (proj2 (Nat.ltb_ge j (n+k)) ltac:(lia)); auto.
Qed.
Lemma contains A t i l : view A t i l -> In i l.
Proof. inversion 1; simpl; auto. Qed.
Lemma perm_cons (x:nat) l k :
  Permutation (x :: l ++ k) (l ++ x :: k).
Proof. apply Permutation_middle. Qed.
Lemma balance A :
  (forall t i l, view A t i l -> Permutation (i::flat_map (sons A) l) l) /\
  (forall f h k, views A f h k -> Permutation (h++flat_map (sons A) k) k).
Proof.
  apply two_ind.
  - intros x i M S. simpl. now rewrite S.
  - intros a i f h l M S F IH. simpl. rewrite S. now constructor.
  - constructor.
  - intros t i l f h k V IH F J. rewrite flat_map_app. simpl.
    apply Permutation_trans with ((i::flat_map (sons A) l) ++ (h++flat_map (sons A) k)).
    + simpl. apply perm_skip. apply Permutation_app_swap_app.
    + apply Permutation_app; auto.
Qed.

Lemma leaves A :
  (forall t i l, view A t i l -> forall x a,
    In x l -> mark A x=inr a -> sons A x=[] /\ In a (vars t)) /\
  (forall f h k, views A f h k -> forall x a,
    In x k -> mark A x=inr a -> sons A x=[] /\ In a (fvars f)).
Proof.
  apply two_ind.
  - intros x i M S z a [<-|[]] E. simpl; split; auto. left. congruence.
  - intros a i f h l M S F IH z b [<-|Z] E; [congruence|eapply IH; eauto].
  - simpl; tauto.
  - intros t i l f h k V IH F J x a X E. simpl. rewrite in_app_iff.
    apply in_app_iff in X. destruct X; [destruct (IH x a)|destruct (J x a)]; auto.
Qed.

(* Graph of a forest, one root per component. The balance invariant
   partitions vertices exactly into roots and indexed edge heads. *)
Definition indicator (h:list nat) i := if in_dec Nat.eq_dec i h then 1 else 0.
Definition graph (A:cells) (h l:list nat) :=
  W.mkDrag l (mark A) (sons A) (indicator h).
Definition balanced (G:W.Drag) (h:list nat) :=
  Permutation (h ++ W.heads G) (W.names G).
Lemma forest_ok A f h l : views A f h l -> NoDup l ->
  Sg.graph_ok (graph A h l).
Proof.
  intros V D. constructor; auto.
  - intros x y X Y. apply (Permutation_in _ (proj2 (balance A) _ _ _ V)).
    apply in_app_iff. right. apply in_flat_map. eauto.
  - intros x a X L. exact (proj1 (proj2 (leaves A) _ _ _ V x a X L)).
Qed.

Lemma nd_parts {T} (l k:list T) :
 NoDup (l++k) <-> NoDup l /\ NoDup k /\ (forall x, In x l -> ~In x k).
Proof.
 induction l as [|x l IH]; simpl.
 - split; [intro; repeat split; auto; constructor|tauto].
 - rewrite !NoDup_cons_iff, in_app_iff,IH. firstorder subst; auto.
Qed.

(* An injective acyclic board into the forest roots cannot overload a target.
   The two-step case includes the wire through a bound right head. *)
Definition injective (w:W.Board) := forall x y z, w x=Some z -> w y=Some z -> x=y.
Definition onto_heads (w:W.Board) h := forall x y, w x=Some y -> In y h.
Lemma end_in (w:W.Board) h x y : onto_heads w h -> W.reaches w x y -> In y h.
Proof. intros T R. induction R; eauto. Qed.

Inductive reversed (w:W.Board) : nat -> nat -> Prop :=
| last_edge : forall x y, w x=Some y -> reversed w x y
| rewind : forall x y z, reversed w x y -> w y=Some z -> reversed w x z.
Lemma reverse_path w x y : W.reaches w x y <-> reversed w x y.
Proof.
 split.
 - induction 1 as [x y E|x y z E R IH]; [now constructor|].
   clear R. induction IH; eauto using rewind,last_edge.
 - induction 1; eauto using W.trans,W.hit.
Qed.
Lemma compare_chains (w:W.Board) (I:injective w) x z :
 reversed w x z ->
 forall y, reversed w y z -> x=y \/ reversed w x y \/ reversed w y x.
Proof.
 intros E. induction E as [x z X|x c z R IH C]; intros y F;
  inversion F as [a b Y|a b d Y Z]; subst.
 - left. eapply I; eauto.
 - assert (x=b) by (eapply I; eauto). subst. auto.
 - assert (c=y) by (eapply I; eauto). subst. auto.
 - assert (c=b) by (eapply I; eauto). subst. apply IH; auto.
Qed.
Lemma singleton_length (l:list nat) :
 NoDup l -> (forall x y, In x l -> In y l -> x=y) -> length l<=1.
Proof.
 intros N D. destruct l as [|x [|y k]]; simpl; auto.
 assert (x=y) by (apply D; simpl; auto). subst. inversion N; subst; simpl in *; tauto.
Qed.
Theorem capacity A h l f w :
 views A f h l -> NoDup l -> W.chain_ok (graph A h l) w ->
 injective w -> onto_heads w h -> W.capacity (graph A h l) w.
Proof.
 intros V N L I O r.
 pose proof (Permutation_NoDup (Permutation_sym (proj2 (balance A) _ _ _ V)) N) as D.
 apply nd_parts in D as [_ [J X]].
 set (d:=graph A h l) in *.
 assert (E:forall x, In x (filter (W.anc d w r) (W.heads d)) ->
                  In x (W.heads d) /\ reversed w x r).
 { intros x Y. apply filter_In in Y as [M P]. split; auto.
   apply reverse_path. exact (proj1 (W.anc_iff r x L) P). }
 unfold W.load. change (length (filter (W.anc d w r) (W.heads d)) <= indicator h r).
 unfold indicator. destruct (in_dec Nat.eq_dec r h) as [Y|Y].
 - apply singleton_length; [now apply NoDup_filter|]. intros x y H K.
   destruct (E x H) as [M P], (E y K) as [Q R].
   destruct (compare_chains I P R) as [Z|[Z|Z]]; auto.
   + exfalso. apply reverse_path in Z. exact (X y (end_in O Z) Q).
   + exfalso. apply reverse_path in Z. exact (X x (end_in O Z) M).
 - destruct (filter _ _) as [|x z] eqn:T; simpl; auto. exfalso. apply Y.
   eapply end_in; [exact O|]. apply reverse_path. exact (proj2 (E x (or_introl eq_refl))).
Qed.

Definition active (A:cells) (b:table) (i:nat) :=
 match mark A i with
 | inl _ => false
 | inr x => match b x with Some _ => true | None => false end
 end.
Definition ports A b l := filter (active A b) l.
Definition payload (A:cells) (b:table) (i:nat) :=
 match mark A i with inl _ => spr 0 | inr x => read b x end.
Lemma ports_read A b :
 (forall t i l, view A t i l -> map (payload A b) (ports A b l) = inventory b t) /\
 (forall f h k, views A f h k ->
   map (payload A b) (ports A b k) = flat_map (take b) (fvars f)).
Proof.
 apply two_ind; unfold ports, inventory; simpl.
 - intros x i X _. unfold active,payload,read,take. rewrite X. destruct (b x) eqn:B; simpl; auto. now rewrite X,B.
 - intros a i f h l L _ _ I. unfold active at 1. rewrite L; auto.
 - auto.
 - intros. rewrite filter_app, map_app, flat_map_app. congruence.
Qed.

Definition attached d (w:W.Board) A b l h :=
 (forall i, In i l -> W.keep w i = negb (active A b i)) /\
 Forall2 (fun i j => w i=Some j) (ports A b l) h /\
 W.chain_ok d w.
Lemma attached_split d w A b l k h :
 attached d w A b (l++k) h ->
 exists h1 h2, h=h1++h2 /\ attached d w A b l h1 /\ attached d w A b k h2.
Proof.
 intros [N [E C]]. unfold ports in E. rewrite filter_app in E.
 destruct (Forall2_app_inv_l _ _ E) as (h1&h2&E1&E2&->).
 exists h1,h2. split; [auto|]. split; (split; [intros; apply N; apply in_app_iff; auto|split; assumption]).
Qed.
Lemma views_split A l k h v :
 views A (kids (l ++ k)) h v ->
 exists h1 h2 v1 v2, h=h1++h2 /\ v=v1++v2 /\
    views A (kids l) h1 v1 /\ views A (kids k) h2 v2.
Proof.
 revert h v. induction l as [|x l IH]; intros h v P.
 - exists [],h,[],v. simpl. auto using no_trees.
 - simpl in P. inversion P; subst.
   match goal with F:views _ _ _ _ |- _ =>
     destruct (IH _ _ F) as (h1&h2&v1&v2&->&->&V&U)
   end.
   exists (i::h1),h2,(l0++v1),v2. simpl. rewrite app_assoc. auto using more.
Qed.
Lemma view_size A f h v : views A (kids f) h v -> length f = length h.
Proof.
 revert h v. induction f; intros h v V; inversion V; subst; simpl; auto.
 f_equal; eauto.
Qed.
Lemma split_mapped {X Y:Type} (f:X->Y) l r s :
 map f l = r ++ s -> exists a b, l=a++b /\ r=map f a /\ s=map f b.
Proof.
 revert l. induction r; intros l E.
 - exists [],l. simpl. auto.
 - destruct l; inversion E; subst.
   destruct (IHr _ H1) as [p [q [-> [-> ->]]]]. exists (x::p),q; auto.
Qed.
Lemma heads_split {X Y:Type} (f:X->Y) a b c d :
 map f (a++b) = c++d -> length a=length c -> c=map f a /\ d=map f b.
Proof.
 rewrite map_app. revert c. induction a; intros [|y c] E F; simpl in *; try discriminate.
 - auto.
 - inversion E; subst. destruct (IHa _ H1 ltac:(lia)). split; congruence.
Qed.

(* Reading a pattern against a list of actual supplied components.
   The result is a permutation of surviving pattern vertices and *all*
   the components. This includes a component wired through the pattern head. *)
Lemma graft A d w b (R:shape d=A) :
 (forall t i l, view A t i l -> forall h v, attached d w A b l h ->
    views (shape (W.wired d w)) (kids (inventory b t)) (map (W.rho d w) h) v ->
    exists k, view (shape (W.wired d w)) (inst (read b) t) (W.rho d w i) k /\
              Permutation k (filter (W.keep w) l ++ v)) /\
 (forall f j l, views A f j l -> forall h v, attached d w A b l h ->
    views (shape (W.wired d w)) (kids (flat_map (take b) (fvars f))) (map (W.rho d w) h) v ->
    exists k, views (shape (W.wired d w)) (finst (read b) f) (map (W.rho d w) j) k /\
              Permutation k (filter (W.keep w) l ++ v)).
Proof.
 apply two_ind.
 - intros x i M S h v [N [E C]] V.
   specialize (N i (or_introl eq_refl)). unfold ports in E. simpl in E.
   unfold active in N,E. rewrite M in N,E.
   unfold inventory in V. simpl in *. unfold take in V. unfold read.
   destruct (b x) as [t|] eqn:F.
   + simpl in N,E,V. inversion E; subst h. inversion V; subst.
     match goal with H: views _ empty _ _ |- _ => inversion H; subst end.
     rewrite N. simpl. rewrite (@W.rho_step _ _ i y C H1).
     eexists; split; [eassumption|]. rewrite app_nil_r. auto.
   + simpl in N,E,V. inversion E; subst. inversion V; subst.
     rewrite N, W.unchanged by now apply W.kept. exists [i]. split; auto.
     constructor; simpl; simpl in *; try congruence.
     match goal with S:W.exits d i=[] |- _ => now rewrite S end.
 - intros a i f j l M S V IH h v [N [E C]] P.
   pose proof (N i (or_introl eq_refl)) as NI. unfold active in NI.
   rewrite M in NI. simpl in NI. unfold ports in E; simpl in E.
   unfold active at 1 in E. rewrite M in E.
   assert (T: attached d w A b l h) by (split; [intros;apply N; now right|split;assumption]).
   destruct (IH h v T P) as [k [Q Y]]. exists (i::k). simpl. rewrite NI.
   rewrite W.unchanged by now apply W.kept. split; [|now constructor].
   eapply branch; [| |exact Q]; rewrite <-R in *; simpl in *; congruence.
 - intros h v _ V. inversion V; subst. exists []. split; constructor.
 - intros t i l f j k U IH F JH h v E P.
   destruct (@attached_split d w A b l k h E) as (h1&h2&->&T&X).
   simpl in P. rewrite flat_map_app in P.
   destruct (@views_split _ _ _ _ _ P) as (c&e&q&r&L&->&M&Y).
   assert (Eq:length h1 = length c).
   { rewrite <- (@view_size _ _ _ _ M). fold (inventory b t). rewrite <- (proj1 (ports_read A b) _ _ _ U), length_map.
     symmetry. exact (Forall2_length (proj1 (proj2 T))). }
   destruct (@heads_split _ _ _ _ _ _ _ L Eq) as [-> ->].
   destruct (IH _ _ T M) as [p [B Bp]], (JH _ _ X Y) as [z [G Gp]].
   exists (p++z). split; [now constructor|]. rewrite filter_app.
   eapply Permutation_trans; [apply Permutation_app; [exact Bp|exact Gp]|].
   rewrite <- !app_assoc. apply Permutation_app_head. apply Permutation_app_swap_app.
Qed.

Lemma board_of (l h :list nat) : NoDup l -> NoDup h -> length l=length h ->
 exists w:W.Board, Forall2 (fun i j => w i = Some j) l h /\
   (forall x, ~In x l -> w x = None) /\ injective w /\ onto_heads w h.
Proof.
 revert h. induction l as [|x l IH]; intros [|y h] L H N; try discriminate.
 - exists (fun _ => None). split; [constructor|].
   unfold injective,onto_heads. split; [auto|]. split; intros; discriminate.
 - apply NoDup_cons_iff in L as [K D], H as [J E].
   destruct (IH h D E ltac:(simpl in N;lia)) as (w & U & V & I & O).
   exists (fun i => if Nat.eq_dec i x then Some y else w i).
   split.
   + constructor; [now destruct (Nat.eq_dec x x)|].
     clear N I V O D E J IH. induction U; constructor.
     * destruct (Nat.eq_dec x0 x); subst; auto. exfalso. apply K. now left.
     * apply IHU. firstorder.
   + split.
     * intros z Z. destruct (Nat.eq_dec z x); subst; simpl in *; [tauto|apply V;tauto].
     * split.
       -- intros i j z M P. destruct (Nat.eq_dec i x), (Nat.eq_dec j x).
          ++ congruence.
          ++ inversion M; subst. exfalso; apply J; exact (O j _ P).
          ++ inversion P; subst. exfalso; apply J; exact (O i _ M).
          ++ eapply I; eauto.
       -- intros i j M. destruct (Nat.eq_dec i x); simpl; [inversion M;auto|right; eauto].
Qed.

Lemma assigned (w:W.Board) l h :
 Forall2 (fun i j => w i=Some j) l h ->
 forall i, In i l -> exists j, In j h /\ w i=Some j.
Proof. induction 1; simpl; intros; [contradiction|]. destruct H1 as [<-|I]; [eauto|].
 destruct (IHForall2 i I); firstorder. Qed.

Lemma link_names w l h :
 Forall2 (fun i j => w i=Some j) l h ->
 (forall x, ~In x l -> w x=None) ->
 forall i, W.keep w i=true <-> ~In i l.
Proof.
 intros F N i. rewrite W.kept. split; auto.
 intros K I. destruct (assigned w F i I) as [j [_ P]]. congruence.
Qed.
Lemma preserve A d w h k f :
 shape d=A -> views A f h k ->
 (forall x, In x k -> w x=None) ->
 views (shape (W.wired d w)) f (map (W.rho d w) h) k.
Proof.
 intros <- V N.
 pose proof (proj2 (balance _) _ _ _ V) as Q.
 assert (E:forall x, In x h -> W.rho d w x=x).
 { intros; apply W.unchanged,N. eapply Permutation_in; [exact Q|apply in_app_iff; auto]. }
 replace (map (W.rho d w) h) with h.
 2: { rewrite <- (map_id h) at 1. symmetry. apply map_ext_in; auto. }
 eapply (proj2 (transport _ _)); [exact V|].
 intros i I. split; [auto|]. simpl. rewrite <- (map_id (W.exits d i)) at 1.
 apply map_ext_in. intros j J. symmetry. apply W.unchanged,N.
 eapply Permutation_in; [exact Q|apply in_app_iff;right;apply in_flat_map; eauto].
Qed.

Lemma hsubset A f h l : views A f h l -> incl h l.
Proof.
  intros T i I. apply (Permutation_in i (proj2 (balance A) _ _ _ T)).
  apply in_app_iff; auto.
Qed.
Lemma all_keep (w:W.Board) l :
 (forall i, In i l -> w i=None) -> filter (W.keep w) l = l.
Proof.
  induction l; simpl; auto. intros E. rewrite (proj2 (W.kept _ _) (E a (or_introl eq_refl))).
  f_equal. apply IHl. firstorder.
Qed.

(* The tree presentation of the final graph includes every vertex and all residual roots. *)
Definition encoded (G:W.Drag) (t:tree) (i:nat) :=
  exists l, view (shape G) t i l /\ Permutation l (W.names G) /\
    NoDup (W.names G) /\ forall v, In v (W.names G) -> W.roots G v = indicator [i] v.

Lemma rooted_balance A l h v (D:NoDup l) (P:Permutation (h++flat_map (sons A) l) l) :
  In v l -> count_occ Nat.eq_dec (flat_map (sons A) l) v + indicator h v = 1.
Proof.
  intro I. apply (proj1 (Permutation_count_occ Nat.eq_dec _ _)) with (x:=v) in P as C.
  rewrite count_occ_app in C.
  pose proof (proj1 (NoDup_count_occ Nat.eq_dec _) D v) as E.
  apply (count_occ_In Nat.eq_dec) in I.
  unfold indicator. destruct (in_dec Nat.eq_dec v h).
  - apply (count_occ_In Nat.eq_dec) in i. lia.
  - apply (count_occ_not_In Nat.eq_dec) in n. lia.
Qed.

Lemma successor_count d w x :
 Sg.graph_ok d -> W.chain_ok d w -> w x=None ->
 W.pred (W.wired d w) x = W.pred d x + W.load d w x.
Proof.
 intros G C N.
 assert (M: W.heads (W.wired d w) = map (W.rho d w) (W.heads d)).
 { unfold W.heads; simpl. generalize (W.names d) as l. intro l.
   induction l as [|i l IH]; simpl; auto.
   unfold W.keep at 1. destruct (w i) as [y|] eqn:E.
   - destruct (@W.typed _ _ C i y E) as [L [[a K] _]].
     pose proof (Sg.leaf G i L K) as Q. unfold Sg.args in Q. now rewrite Q.
   - simpl. now rewrite map_app,IH. }
 unfold W.pred,W.load. rewrite M, W.count_filter,W.count_direct.
 apply W.partition_count; intro i.
 - rewrite !Nat.eqb_eq,(W.anc_iff x i C). split.
   + intros <-. apply W.resolves.
   + intros H. apply W.terminal_unique; auto.
 - rewrite Nat.eqb_eq,(W.anc_iff x i C). intros ->. apply (W.free C).
Qed.

Lemma result A f h l w t i k :
 views A f h l -> NoDup l -> W.valid (graph A h l) w ->
 view (shape (W.wired (graph A h l) w)) t i k ->
 Permutation k (filter (W.keep w) l) ->
 encoded (W.wired (graph A h l) w) t i.
Proof.
  intros F D C M P. set (d:=graph A h l) in *.
  exists k. split; auto. split; auto. split; [now apply NoDup_filter|].
  intros v V. apply W.alive in V as [L N].
  pose proof (successor_count v (forest_ok F D) (proj1 C) N) as Y.
  pose proof (rooted_balance A h v D (proj2 (balance A) _ _ _ F) L) as X.
  assert (Q:Permutation ([i] ++ W.heads (W.wired d w)) (filter (W.keep w) l)).
  { unfold W.heads. simpl. apply Permutation_trans with (i::flat_map (W.exits (W.wired d w)) k).
    - apply perm_skip. apply Permutation_flat_map; now apply Permutation_sym.
    - eapply Permutation_trans; [exact (proj1 (balance _) _ _ _ M)|exact P]. }
  pose proof (rooted_balance (shape (W.wired d w)) [i] v (NoDup_filter (W.keep w) D) Q
    (proj2 (W.alive d w v) (conj L N))) as Z.
  destruct C as [_ K]. specialize (K v).
  change (W.pred d v + W.roots d v = 1) in X.
  change (W.pred (W.wired d w) v + indicator [i] v = 1) in Z.
  change (W.roots d v - W.load d w v = indicator [i] v). fold d in Y. lia.
Qed.

Definition read_graph (G:W.Drag) (x:nat) (t:tree) : Prop.
Proof. exact (exists l, view (shape G) t x l /\ incl l (W.names G)). Defined.
Lemma view_bisim G H x y t :
 read_graph G x t -> read_graph H y t -> Sg.bisim G H x y.
Proof.
 intros U V. exists (fun i j => exists r, read_graph G i r /\ read_graph H j r).
 split; [|eauto].
 intros i j [r [[l [X D]] [k [Y E]]]].
 split; [apply D; eauto using contains|]. split; [apply E; eauto using contains|].
 assert (M: forall f h g l k, views (shape G) f h l -> views (shape H) f g k ->
   incl l (W.names G) -> incl k (W.names H) ->
   Forall2 (fun i j => exists r, read_graph G i r /\ read_graph H j r) h g).
 { intros f. induction f; intros h g p q F J A B; inversion F; inversion J; subst.
   - constructor.
   - constructor.
     + unfold read_graph. eexists; split; eexists; split; [eassumption| |eassumption|];
         intros u I; [apply A|apply B]; apply in_app_iff; auto.
     + eapply IHf; [eassumption|eassumption| |]; intros u I;
         [apply A|apply B]; apply in_app_iff; auto. }
 destruct r.
 - inversion X; inversion Y; subst. unfold Sg.label, Sg.args. simpl in *.
   split; [congruence|]. repeat match goal with E:W.exits _ _ = [] |- _ => rewrite E end; constructor.
 - inversion X; inversion Y; subst. unfold Sg.label, Sg.args. simpl in *.
   split; [congruence|]. repeat match goal with E:W.exits _ _ = _ |- _ => rewrite E end.
   eapply M; [eassumption|eassumption| |]; intros u I; [apply D|apply E]; now right.
Qed.

Lemma get_payload A b l h k (w:W.Board) :
 views A (kids (map (payload A b) l)) h k ->
 Forall2 (fun i j => w i=Some j) l h ->
 forall i, In i l -> exists j v, w i=Some j /\ view A (payload A b i) j v /\ incl v k.
Proof.
 intros M F. revert k M. induction F; intros k M i I; [contradiction|].
 simpl in M. inversion M; subst. destruct I as [<-|I].
 - do 2 eexists. split; [exact H|]. split; [eassumption|]. apply incl_appl; auto using incl_refl.
 - match goal with J:views _ _ _ _ |- _ =>
      destruct (IHF _ J i I) as (z&v&Z&V&B) end.
   exists z,v. repeat split; auto using incl_appr.
Qed.

Definition hole z v : table := fun x => if Nat.eq_dec x z then Some v else None.
Definition world A a i h k u v := graph A (a::i::h) (k++u++v).

Lemma variable_port A b i :
 active A b i=true -> exists x t, mark A i=inr x /\ b x=Some t.
Proof.
 unfold active. destruct (mark A i); [discriminate|].
 destruct (b n) eqn:E; [eauto|discriminate].
Qed.

Definition exact_pattern G b u v (w:W.Board) :=
 forall x a, In x u -> W.lbl G x=inr a ->
 match b a with
 | None => w x=None
 | Some t => exists y, In y v /\ w x=Some y /\
     read_graph G y t /\ read_graph (W.wired G w) (W.rho G w x) t
 end.

Lemma compile A K o k b p i u h v ztable
 (Outer:view A K o k)
 (P:view A p i u)
 (F:views A (kids (inventory b p)) h v)
 (D:NoDup (k++u++v))
 (Single:inventory ztable K=[inst (read b) p]) :
 let G:=world A o i h k u v in
 exists w:W.Board, W.valid G w /\ attached G w A b u h /\ attached G w A ztable k [i] /\ exact_pattern G b u v w /\
   (forall x, In x k -> (if active A ztable x then w x=Some i else w x=None)) /\
   (forall x, In x v -> w x=None) /\
   encoded (W.wired G w) (inst (read ztable) K) (W.rho G w o).
Proof.
 intro G.
 assert (L:views A (join K (join p (kids (inventory b p)))) (o::i::h) (k++u++v))
   by auto using more.
 pose proof (Permutation_NoDup (Permutation_sym (proj2 (balance _) _ _ _ L)) D) as ND.
 apply nd_parts in ND as [N _]. inversion N; subst.
 pose proof (proj1 (ports_read A ztable) _ _ _ Outer) as T.
 rewrite Single in T.
 destruct (ports A ztable k) as [|j tail] eqn:J; [discriminate|].
 destruct tail; [|discriminate].
 assert (H:In j k).
 { assert (In j (ports A ztable k)) by (rewrite J;now left). apply filter_In in H;tauto. }
 destruct (proj1 (nd_parts _ _) D) as [DK [DUV M]].
 destruct (proj1 (nd_parts _ _) DUV) as [DU [DV Q]].
 assert (E:length (j::ports A b u)=length (i::h)).
 { simpl. f_equal. rewrite <- (@view_size _ _ _ _ F), <- (proj1 (ports_read _ b) _ _ _ P),length_map. auto. }
 assert (No:NoDup (j::ports A b u)).
 { constructor; [|apply NoDup_filter;auto]. intro I. apply filter_In in I.
   apply (M j H),in_app_iff;tauto. }
 destruct (board_of No (proj2 (proj1 (NoDup_cons_iff _ _) N)) E) as (w&R&Free&Inj&O).
 inversion R; subst.
 assert (J0:w j=Some i) by auto.
 assert (R0:Forall2 (fun x y=>w x=Some y) (ports A b u) h) by auto.
 assert (vfree:forall x, In x v -> w x=None).
 { intros x X. apply Free. intros [<-|B].
   - apply (M j H),in_app_iff;auto.
   - apply filter_In in B; apply (Q x (proj1 B)); auto. }
 assert (Jk:forall x, In x k -> (if active A ztable x then w x=Some i else w x=None)).
 { intros x X. destruct (active A ztable x) eqn:Y.
   - assert (B:In x (ports A ztable k)) by (apply filter_In;auto).
     rewrite J in B. destruct B as [<-|[]]; auto.
   - apply Free. intros [A0|B].
     + subst x. assert (AH:In j (ports A ztable k)) by (rewrite J;now left).
       apply filter_In in AH. destruct AH. congruence.
     + apply filter_In in B. apply (M _ X),in_app_iff;tauto. }
 assert (Pat:forall x, In x u -> W.keep w x=negb (active A b x)).
 { intros x X. destruct (active A b x) eqn:B; simpl.
   - assert (R1:In x (ports A b u)) by (apply filter_In;auto).
     destruct (assigned w R0 x R1) as [y [_ Y]]. unfold W.keep. now rewrite Y.
   - apply W.kept, Free. intros [<-|B1]; [apply (M _ H),in_app_iff;auto|].
     apply filter_In in B1. destruct B1. congruence. }
 assert (C: W.chain_ok G w).
 { split.
   - intros x y X. assert (R1:In x (j::ports A b u)).
     { destruct (in_dec Nat.eq_dec x (j::ports A b u)); auto. pose proof (Free _ n); congruence. }
     assert (V:In y (W.names G)).
     { apply (@hsubset A _ _ _ L); right. exact (O x _ X). }
     split; [|split; [|exact V]].
     + unfold G,world; simpl. apply in_app_iff.
       destruct R1 as [<-|B]; auto. apply filter_In in B. right. apply in_app_iff;tauto.
     + unfold W.sprout,G,world; simpl.
       destruct R1 as [<-|B].
       * assert (R2:In j (ports A ztable k)) by (rewrite J;now left).
         apply filter_In in R2. destruct (variable_port _ _ _ (proj2 R2)) as (a&t&U&_). eauto.
       * apply filter_In in B. destruct (variable_port _ _ _ (proj2 B)) as (a&t&U&_). eauto.
   - assert (A0: forall x y, w x=Some y ->
       (if Nat.eq_dec y j then 2 else if in_dec Nat.eq_dec y u then 1 else 0) <
       (if Nat.eq_dec x j then 2 else if in_dec Nat.eq_dec x u then 1 else 0)).
     { intros x y X. destruct (O _ _ X) as [<-|Y].
       - assert (x=j) by eauto. subst. assert (IU:In i u) by eauto using contains.
         assert (i<>j) by (intro; subst; apply (M _ H),in_app_iff;auto).
         repeat destruct Nat.eq_dec; try congruence; destruct (in_dec Nat.eq_dec i u); lia.
       - pose proof (@hsubset _ _ _ _ F _ Y) as V.
         assert (y<>j) by (intro;subst; apply (M _ H),in_app_iff;auto).
         assert (~ In y u) by (intro; eapply Q; eauto).
         destruct (Nat.eq_dec y j); [contradiction|].
         destruct (in_dec Nat.eq_dec y u); [contradiction|].
         destruct (Nat.eq_dec x j); [lia|]. destruct (in_dec Nat.eq_dec x u); [lia|].
         assert (B:w x=None) by (apply Free; intros [A1|B]; [congruence|apply filter_In in B;tauto]).
         congruence. }
     intros x B. enough (forall z y, W.reaches w z y ->
       (if Nat.eq_dec y j then 2 else if in_dec Nat.eq_dec y u then 1 else 0) <
       (if Nat.eq_dec z j then 2 else if in_dec Nat.eq_dec z u then 1 else 0)).
     { specialize (H0 _ _ B); lia. }
     intros z y T0; induction T0; eauto; eapply Nat.lt_trans; eauto. }
 assert (V:W.valid G w).
 { split; auto. eapply capacity; [exact L|exact D|auto|auto|].
   intros x y X. right. eauto. }
 assert (Eta:shape G=A) by (unfold G,world;destruct A;reflexivity).
 exists w. split; [auto|].
 assert (Fp:views (shape (W.wired G w)) (kids (inventory b p)) (map (W.rho G w) h) v).
 { apply (@preserve A G w h v _ Eta F vfree). }
 assert (AT:attached G w A b u h) by (split;auto).
 assert (KT:attached G w A ztable k [i]).
 { split; [|split;[rewrite J;auto using Forall2_cons, Forall2_nil|auto]].
   intros x X. specialize (Jk x X). unfold W.keep. destruct (active A ztable x); now rewrite Jk. }
 split;[exact AT|]. split;[exact KT|]. split.
 - intros x a X B. change (mark A x=inr a) in B.
   specialize (Pat x X). unfold active in Pat. rewrite B in Pat.
   destruct (b a) as [t|] eqn:Ba; [|now apply W.kept].
   assert (R1:In x (ports A b u)) by (apply filter_In;split;auto; unfold active;now rewrite B,Ba).
   pose proof (proj1 (ports_read A b) _ _ _ P) as Map.
   rewrite <-Map in F.
   destruct (@get_payload A b _ _ _ w F R0 x R1) as (y&l&Y&U&Z).
   unfold payload,read in U. rewrite B,Ba in U.
   pose proof (Z y (contains U)) as Yv.
   exists y; split;auto. split;auto. split.
   + exists l; split;[now rewrite Eta|]. apply incl_appr,incl_appr; auto.
   + rewrite (@W.rho_step _ _ _ _ C Y), W.unchanged by auto.
     exists l; split.
     * eapply (proj1 (transport _ _)); [exact U|].
       intros r Hr; split;auto. simpl. rewrite <- (map_id (sons A r)) at 1.
       apply map_ext_in. intros q Hq. symmetry. apply W.unchanged,vfree.
       pose proof (@Sg.closed_args _ (forest_ok F DV) _ _ (Z r Hr) Hq); auto.
     * intros q Hq. apply W.alive. split;auto. simpl. rewrite !in_app_iff; auto.
 - split;auto. split;auto.
   destruct (proj1 (@graft A G w b Eta) _ _ _ P _ _ AT Fp) as (l&U&L0).
   assert (O1:views (shape (W.wired G w)) (kids (inventory ztable K)) (map (W.rho G w) [i]) l).
   { rewrite Single. replace l with (l++[]) at 1 by apply app_nil_r. constructor; auto using no_trees. }
   destruct (proj1 (@graft A G w ztable Eta) _ _ _ Outer _ _ KT O1) as (k'&U'&L1).
   eapply result; [exact L|exact D|exact V|exact U'|].
   rewrite !filter_app,(all_keep w v vfree). eapply Permutation_trans; [exact L1|].
   apply Permutation_app_head; auto.
Qed.

Lemma reorder A m n (P:Permutation m n) h v :
 views A (kids m) h v ->
 exists j u, views A (kids n) j u /\ Permutation h j /\ Permutation v u.
Proof.
 revert h v. induction P; intros h v V.
 - exists h,v;auto.
 - inversion V; subst. destruct (IHP _ _ H4) as (j&u&E&Q&R).
   exists (i::j),(l0++u); split; [now constructor|]. auto using perm_skip,Permutation_app_head.
 - inversion V; subst. inversion H4; subst.
   do 2 eexists. split;[constructor; [eassumption|constructor;eassumption]|].
   split; [apply perm_swap|apply Permutation_app_swap_app].
 - destruct (IHP1 _ _ V) as (j&u&E&Q&R).
   destruct (IHP2 _ _ E) as (i&t&V'&X&Y).
   exists i,t; eauto using Permutation_trans.
Qed.
Lemma finst_cat s l k : finst s (cat l k) = cat (finst s l) (finst s k).
Proof. induction l; simpl; congruence. Qed.
Lemma literal z v f :
 ~In z (fvars f) ->
 finst (read (hole z v)) f = f /\ flat_map (take (hole z v)) (fvars f) = [].
Proof.
 intro N. assert (Hb: forall x, In x (fvars f) -> hole z v x=None).
 { intros x X. unfold hole. destruct (Nat.eq_dec x z); subst; tauto. }
 split.
 - apply (proj2 (no_change _)). intros x X. unfold read. now rewrite Hb.
 - exact (inactive (hole z v) (op 0 f) Hb).
Qed.
Lemma one_hole K z v : ~In z (outside K) ->
  inst (read (hole z v)) (fill K (spr z)) = fill K v /\
  inventory (hole z v) (fill K (spr z)) = [v].
Proof.
 unfold outside,inventory. induction K; simpl.
 - intros. unfold read,hole,take. destruct (Nat.eq_dec z z). split; auto. contradiction.
 - rewrite !vcat. simpl. rewrite !in_app_iff. intros H.
   destruct IHK as [P Q]; [tauto|].
   destruct (literal z v f ltac:(tauto)) as [U V],
     (literal z v f0 ltac:(tauto)) as [M N].
   rewrite finst_cat, !flat_map_app. simpl. rewrite P,Q,U,V,M,N. auto.
Qed.
Lemma passive A f h v :
 views A (kids f) h v -> forall i x, In i v -> mark A i=inr x ->
 exists t, In t f /\ In x (vars t).
Proof.
 intros V i x I E. apply list_var. exact (proj2 (proj2 (leaves A) _ _ _ V i x I E)).
Qed.

(* Uniform description of the original and resolved targets at every port. *)
Definition specification (G:W.Drag) (w:W.Board) b z i :=
 forall x a, Sg.live G x -> W.lbl G x=inr a ->
 if Nat.eq_dec a z then w x=Some i else
 match b a with
 | None => w x=None
 | Some t => exists y, w x=Some y /\
   read_graph G y t /\ read_graph (W.wired G w) (W.rho G w x) t
 end.

Lemma coherent G w b z i :
 Sg.graph_ok G -> W.valid G w -> specification G w b z i -> Sg.coherent G w.
Proof.
 intros O V X. pose proof (proj1 V) as C. split.
 - intros x y L R E. unfold Sg.label in E.
   destruct (W.lbl G y) eqn:K.
   + unfold Sg.keep,W.keep.
     rewrite (@W.internal_stays _ _ x (W.typed C) (ex_intro _ n E)).
     rewrite (@W.internal_stays _ _ y (W.typed C) (ex_intro _ n K));auto.
   + pose proof (X x n L E) as P. pose proof (X y n R K) as Q.
     unfold Sg.keep,W.keep. destruct (Nat.eq_dec n z); [now rewrite P,Q|].
     destruct (b n); [destruct P as [? [? _]],Q as [? [? _]]|now rewrite P,Q].
     match goal with U:w x=Some _,D:w y=Some _ |- _ => now rewrite U,D end.
 - intros x y L R E U D. unfold Sg.label in E.
   unfold Sg.keep,W.keep in U,D. destruct (w x) eqn:P;[|discriminate].
   destruct (@W.typed _ _ C x n P) as [_ [[a K] _]].
   pose proof (X x a L K) as M. rewrite E in K. pose proof (X y a R K) as N.
   destruct (Nat.eq_dec a z).
   + unfold Sg.output,Sg.resolve. rewrite (@W.rho_step _ _ x i C M),(@W.rho_step _ _ y i C N).
     apply Sg.bisim_refl; [exact (@Sg.output_ok G w O V)|].
     apply W.rho_in; [auto|exact (proj2 (proj2 (@W.typed _ _ C x i M)))].
   + destruct (b a); [|congruence].
     destruct M as [? [_ [_ M]]],N as [? [_ [_ N]]]. eapply view_bisim; eauto.
Qed.

Definition clean_supply (b:table) (K:context) (p:tree) (z:nat) :=
  clean b K (inventory b p) /\
  ~ In z (outside K) /\ ~ In z (vars p) /\
  (forall t, In t (inventory b p) -> ~ In z (vars t)).
Definition realization A z o k b i u h v (w:W.Board) (s:tree) :=
 let G := world A o i h k u v in
 W.valid G w /\ Sg.coherent G w /\ exact_pattern G b u v w /\
 (forall x, In x k -> if active A (hole z (spr 0)) x then w x=Some i else w x=None) /\
 (forall x, In x v -> w x=None) /\
 encoded (W.wired G w) s (W.rho G w o).

Lemma realize A K z o k b p i u h v
 (Outer:view A (fill K (spr z)) o k)
 (P:view A p i u)
 (F:views A (kids (inventory b p)) h v)
 (D:NoDup (k++u++v))
 (Fresh:clean_supply b K p z) :
 exists w, realization A z o k b i u h v w (fill K (inst (read b) p)) /\
   attached (world A o i h k u v) w A b u h /\
   attached (world A o i h k u v) w A (hole z (inst (read b) p)) k [i].
Proof.
 destruct Fresh as [C [N [P0 V0]]].
 set (G:=world A o i h k u v).
 destruct (one_hole K z (inst (read b) p) N) as [X Y].
 destruct (@compile A _ o k b p i u h v _ Outer P F D Y) as (w & L & AT & KT & Pat & B & U & E).
 rewrite X in E. exists w. split;[|auto]. split; [exact L|].
 assert (B0:forall x, In x k -> if active A (hole z (spr 0)) x then w x=Some i else w x=None).
 { intros x I. specialize (B x I). unfold active,hole in *.
   destruct (mark A x); auto. destruct (Nat.eq_dec n z); auto. }
 split; [|auto].
 apply (@coherent G w b z i); auto.
 - eapply forest_ok; [eapply more; [exact Outer|eapply more; eauto]|exact D].
 - intros x a R M. change (In x (k++u++v)) in R. change (mark A x=inr a) in M.
   rewrite !in_app_iff in R. destruct R as [I|[I|I]].
   + pose proof (proj2 (proj1 (leaves A) _ _ _ Outer x a I M)) as J.
     apply fill_names in J. simpl in J.
     specialize (B0 x I). unfold active,hole in B0. rewrite M in B0.
     destruct (Nat.eq_dec a z);auto. rewrite (C a);[exact B0|left].
     destruct J as [J|[J|J]]; congruence || contradiction.
   + specialize (Pat x a I M). destruct (Nat.eq_dec a z).
     * subst a. exact (False_rect _ (P0 (proj2 (proj1 (leaves A) _ _ _ P x z I M)))).
     * destruct (b a);auto. destruct Pat as (y&_&U'&V'&W'). eauto.
   + destruct (@passive _ _ _ _ F x a I M) as (t&J&J').
     destruct (Nat.eq_dec a z);[subst a;exfalso;exact (V0 _ J J')|].
     rewrite (C a);[auto|right;eauto].
Qed.

Definition agreements G G' (w w':W.Board) l r :=
 forall x y a, In x l -> In y r -> W.lbl G x=inr a -> W.lbl G' y=inr a ->
 (w x=None /\ w' y=None) \/
 exists i j, w x=Some i /\ w' y=Some j /\ Sg.bisim G G' i j.
Lemma paired_bindings G G' w w' l r b v v' :
 exact_pattern G b l v w -> exact_pattern G' b r v' w' -> agreements G G' w w' l r.
Proof.
 intros X Y i j a I J M N. specialize (X _ _ I M). specialize (Y _ _ J N).
 destruct (b a) as [t|]; [|auto].
 destruct X as [x [_ [U [P _]]]], Y as [y [_ [V [Q _]]]].
 right. exists x,y. split; auto. split; auto. exact (view_bisim P Q).
Qed.

(* One shared outer context and one common forest of value copies.
   Permutations preserve its vertex set, root multiplicities and all
   labels and exits. Pattern vertices are fresh on both sides. *)
Definition named_step l r s t :=
 exists (d:subst) (K:context) z (b:table)
     (A:cells) (o i j:nat) k u v h m h' m' (w w':W.Board),
    specializes l r d /\
    let p:=inst d l in let q:=inst d r in
    clean_supply b K p z /\ clean_supply b K q z /\
    NoDup (k++u++v++m) /\
    view A (fill K (spr z)) o k /\
    view A p i u /\ view A q j v /\
    views A (kids (inventory b p)) h m /\
    views A (kids (inventory b q)) h' m' /\
    Permutation h h' /\ Permutation m m' /\
    realization A z o k b i u h m w s /\
    realization A z o k b j v h' m' w' t /\
    agreements (world A o i h k u m) (world A o j h' k v m') w w' u v.

Lemma allocate_parts K p q l :
 exists A o i j k u v h m, NoDup (k++u++v++m) /\
   view A K o k /\ view A p i u /\ view A q j v /\ views A (kids l) h m.
Proof.
 destruct (proj2 allocate (join K (join p (join q (kids l)))) 0) as (A&H&n&E).
 pose proof (seq_NoDup n 0) as D.
 remember (seq 0 n) as L. clear HeqL.
 inversion E; subst; clear E.
 match goal with F:views _ (join _ _) _ _ |- _ => inversion F; subst; clear F end.
 match goal with F:views _ (join _ _) _ _ |- _ => inversion F; subst; clear F end.
 do 9 eexists. repeat split; eassumption.
Qed.

Lemma omit {T:Type} (a b c:list T) : NoDup (a++b++c) -> NoDup (a++c).
Proof.
 rewrite !nd_parts. intros [X [[Y [Z W]] U]]. repeat split;auto. intros i I J. apply (U _ I),in_app_iff;auto.
Qed.

Theorem compile_step l r s t :
 tree_step l r s t -> named_step l r s t.
Proof.
 intros (d&K&b&L&R&Spec&Prod&Prod'&P).
 apply product_spec in Prod as [D [X ->]]. apply product_spec in Prod' as [F [Y ->]].
 set (p:=inst d l) in *. set (q:=inst d r) in *.
 destruct (finite_names (outside K ++ vars p ++ vars q ++
        flat_map vars (inventory b p) ++ flat_map vars (inventory b q))) as [z Z].
 assert (Fresh: ~In z (outside K ++ vars p ++ vars q ++
        flat_map vars (inventory b p) ++ flat_map vars (inventory b q))).
 { intro I. specialize (Z z I). lia. }
 rewrite !in_app_iff, !in_flat_map in Fresh.
 assert (Fp:clean_supply b K p z) by (unfold clean_supply;firstorder).
 assert (Fq:clean_supply b K q z) by (unfold clean_supply;firstorder).
 destruct (allocate_parts (fill K (spr z)) p q (inventory b p))
    as (A&o&i&j&k&u&v&h&m&N&O&U&V&M).
 destruct (reorder P M) as (h'&m'&M'&Ph&Pm).
 assert (Nl:NoDup (k++u++m)).
 { rewrite app_assoc. apply (omit (k++u) v m). now rewrite <-app_assoc. }
 assert (Nr:NoDup (k++v++m')).
 { eapply Permutation_NoDup; [apply Permutation_app_head,Permutation_app_head;exact Pm|].
   apply (omit k u (v++m)); auto. }
 destruct (realize O U M Nl Fp) as [w [R _]].
 destruct (realize O V M' Nr Fq) as [w' [R' _]].
 exists d,K,z,b,A,o,i,j,k,u,v,h,m,h',m',w,w'.
 split; [exact Spec|]. cbv zeta. fold p q. rewrite X,Y.
 repeat first [assumption | split].
 exact (paired_bindings (proj1 (proj2 (proj2 R))) (proj1 (proj2 (proj2 R')))).
Qed.

Theorem theorem93_graph l r s t :
  good_rule l r -> term_step l r s t -> named_step l r s t.
Proof. intros G T. apply compile_step, theorem93; auto. Qed.

(* The bare graph conclusion forgets allocations, the one-hole context,
   the substitution table and the order in which the supply was used. *)
Definition context_agreements (P Q C:W.Drag) (w w':W.Board) :=
 forall x y a, In x (W.names P) -> In y (W.names Q) ->
 W.lbl P x=inr a -> W.lbl Q y=inr a ->
 (w x=None /\ w' y=None) \/
 exists i j, w x=Some i /\ w' y=Some j /\ Sg.bisim C C i j.
Definition product_data (G C P:W.Drag) w i :=
 W.union_data P C G /\ Sg.graph_ok G /\
 (forall x, In x (W.names P) -> ~In x (W.names C)) /\
 (forall x, In x (W.names P) -> W.roots G x = W.roots P x) /\
 (forall x, In x (W.names C) -> W.roots G x = W.roots C x) /\
 W.valid G w /\ Sg.coherent G w /\
 (forall x y, In x (W.names P) -> w x=Some y -> In y (W.names C)) /\
 (forall x y, In x (W.names C) -> w x=Some y -> y=i).

Definition graph_step l r s t :=
 exists d P Q C G H w w' i j a b,
   specializes l r d /\
   Sg.graph_ok C /\ Sg.graph_ok P /\ Sg.graph_ok Q /\
   encoded P (inst d l) i /\ encoded Q (inst d r) j /\
   (forall x, In x (W.names P) -> ~In x (W.names Q)) /\
   product_data G C P w i /\ product_data H C Q w' j /\
   (forall x, In x (W.names C) -> (w x=None <-> w' x=None)) /\
   context_agreements P Q C w w' /\
   encoded (W.wired G w) s a /\ encoded (W.wired H w') t b.

Lemma unit_tree A t i l (T:view A t i l) (D:NoDup l) :
 encoded (graph A [i] l) t i.
Proof. exists l. unfold graph. simpl. destruct A. repeat split;auto. Qed.
Lemma as_tree_graph A x i u (V:view A x i u) (D:NoDup u) :
 Sg.graph_ok (graph A [i] u).
Proof.
 eapply forest_ok with (f:=join x empty);[|exact D].
 replace u with (u++[]) at 1 by apply app_nil_r. constructor;[exact V|constructor].
Qed.
Lemma same_indicator h k : Permutation h k -> forall i, indicator h i=indicator k i.
Proof.
 intros P i. unfold indicator.
 destruct (in_dec Nat.eq_dec i h), (in_dec Nat.eq_dec i k); auto;
 exfalso; eauto using Permutation_in, Permutation_sym.
Qed.
Lemma to_data A z o k b i u h v w s m c K p
 (O:view A (fill K (spr z)) o k)
 (X:view A p i u) (F:views A (kids (inventory b p)) h v)
 (D:NoDup (k++u++v))
 (Ph:Permutation h c) (Pm:Permutation v m)
 (R:realization A z o k b i u h v w s) :
 product_data (world A o i h k u v) (graph A (o::c) (k++m)) (graph A [i] u) w i.
Proof.
 destruct (proj1 (nd_parts _ _) D) as [Dk [Du N]].
 destruct (proj1 (nd_parts _ _) Du) as [U0 [V0 Q]].
 assert (M:forall x, In x m <-> In x v).
 { intros;split; eauto using Permutation_in,Permutation_sym. }
 assert (L:In o k) by eauto using contains.
 assert (J:In i u) by eauto using contains.
 assert (Fr:forall x, In x h -> In x v) by exact (@hsubset _ _ _ _ F).
 destruct R as (Valid&T&Orig&Cross&Inactive&End).
 split.
 { constructor; [intro x;simpl;rewrite !in_app_iff,M;tauto| |]; intros;split;auto. }
 split.
 { eapply forest_ok; [eapply more; [exact O|eapply more; eauto]|exact D]. }
 split.
 { simpl. intros x I P. apply in_app_iff in P.
   destruct P as [P|P]; [apply (N _ P),in_app_iff;auto| apply (Q _ I),M;auto]. }
 split.
 { simpl. intros x I. unfold indicator.
   destruct (in_dec Nat.eq_dec x (o::i::h)), (in_dec Nat.eq_dec x [i]); auto;
   simpl in *; exfalso.
   + destruct i0 as [<-|[E|Y]];[apply (N _ L),in_app_iff;auto|tauto|exact (Q _ I (Fr _ Y))].
   + tauto. }
 split.
 { intros x X0. change (In x (k++m)) in X0. apply in_app_iff in X0.
   assert (N0:i<>x).
   { intro E; subst x. destruct X0 as [I|I]; [apply (N _ I),in_app_iff;auto|apply (Q _ J),M;auto]. }
   change (indicator (o::i::h) x=indicator (o::c) x).
   rewrite <- (same_indicator (perm_skip o Ph)). unfold indicator.
   destruct (in_dec Nat.eq_dec x (o::i::h)),(in_dec Nat.eq_dec x (o::h)); simpl in *;tauto. }
 split; [auto|]. split; [auto|]. split.
 - intros x y I Y. destruct (@W.typed _ _ (proj1 Valid) _ _ Y) as [_ [[a B] _]].
   specialize (Orig x a I B). destruct (b a) as [t|]; [|congruence].
   destruct Orig as (y' & I' & Y' & _). rewrite Y in Y'. inversion Y'; subst.
   simpl. apply in_app_iff. right. apply M;auto.
 - intros x y I Y. simpl in I. apply in_app_iff in I as [I|I].
   + specialize (Cross x I). destruct (active _ _ _); congruence.
   + apply M in I. specialize (Inactive _ I); congruence.
Qed.

(* A pointed comparison of untouched supplied trees also holds in
   the standalone context: the same visits and labels are present. *)
Lemma supply_reads A o i h k u v y t :
 In y v -> read_graph (world A o i h k u v) y t ->
 forall f,views A f h v ->
 read_graph (graph A (o::h) (k++v)) y t.
Proof.
 intros Y [l [V I]] f F.
 assert (sub:forall j, In j v -> forall z, In z (sons A j) -> In z v).
 { intros j J z Z. apply (Permutation_in z (proj2 (balance A) _ _ _ F)).
   apply in_app_iff. right. apply in_flat_map. eauto. }
 assert (B: forall t i l, view A t i l -> In i v -> incl l v).
 { assert (G:
    (forall t i l, view A t i l -> In i v -> incl l v) /\
    (forall f h l, views A f h l -> incl h v -> incl l v)).
   { apply two_ind.
     - intros x j E N L. intros u0 [<-|[]];auto.
     - intros a j g r m M J X IH K. apply incl_cons; auto.
       apply IH. rewrite <- J. intros x0 X0. exact (sub _ K _ X0).
     - intros. intros u0 [].
     - intros t0 j l0 g r m P IH U J W0. apply incl_app.
       + apply IH,W0; now left.
       + apply J. intros z Z. apply W0;now right. }
   exact (proj1 G). }
 exists l. split;auto. apply incl_appr. apply (B t y l); auto.
 unfold world,graph in V. simpl in V. destruct A. exact V.
Qed.

Lemma forget_witnesses l r s t : named_step l r s t -> graph_step l r s t.
Proof.
 intros (d&K&z&b&A&o&i&j&k&u&v&h&m&h'&m'&w&w'&Sp&Fp&Fq&N&O&U&V&M&M'&Ph&Pm&R&R'&Z).
 assert (Nl:NoDup (k++u++m)).
 { rewrite app_assoc. apply (omit (k++u) v m). now rewrite <-app_assoc. }
 assert (Nr:NoDup (k++v++m')).
 { eapply Permutation_NoDup; [apply Permutation_app_head,Permutation_app_head;exact Pm|].
   apply (omit k u (v++m)); auto. }
 set (C:=graph A (o::h) (k++m)).
 set (G:=world A o i h k u m). set (H:=world A o j h' k v m').
 exists d,(graph A [i] u),(graph A [j] v),C,G,H,w,w',i,j,(W.rho G w o),(W.rho H w' o).
 destruct (proj1 (nd_parts _ _) N) as [_ [Nuv _]].
 destruct (proj1 (nd_parts _ _) Nuv) as [Nu [Nv J]].
 split; [auto|]. split.
 { eapply forest_ok with (f:=join (fill K (spr z)) (kids (inventory b (inst d l)))).
   - constructor; assumption.
   - exact (omit k u m Nl). }
 split; [exact (as_tree_graph U Nu)|].
 split; [exact (as_tree_graph V (proj1 (proj1 (nd_parts _ _) Nv)))|].
 split;[now apply unit_tree|].
 split; [apply unit_tree;[exact V|exact (proj1 (proj1 (nd_parts _ _) Nv))]|].
 split; [intros x X Y;apply (J _ X),in_app_iff;auto|].
 split; [exact (to_data K O U M Nl (Permutation_refl h) (Permutation_refl m) R)|].
 split; [exact (to_data K O V M' Nr (Permutation_sym Ph) (Permutation_sym Pm) R')|].
 destruct R as (_&_&P&J0&J1&Q), R' as (_&_&P'&J2&J3&Q').
 split.
 { intros x X. simpl in X. apply in_app_iff in X as [X|X].
   - specialize (J0 x X). specialize (J2 x X). destruct (active _ _ _); split;congruence.
   - rewrite (J1 _ X), (J3 x (Permutation_in x Pm X)); tauto. }
 split; [|auto].
 intros x y a X Y Ux Vy. specialize (P x a X Ux). specialize (P' y a Y Vy).
 destruct (b a) as [e|]; [|auto].
 destruct P as (i0&X0&A0&B0&_), P' as (j0&Y0&A1&B1&_).
 right. exists i0,j0. split; [exact A0|]. split;[exact A1|].
 pose proof (@supply_reads _ _ _ _ _ _ _ _ _ X0 B0 _ M) as BX.
 pose proof (@supply_reads _ _ _ _ _ _ _ _ _ Y0 B1 _ M') as BY.
 apply (view_bisim BX). destruct BY as [l0 [L0 N0]].
 exists l0. split; [exact L0|]. intros x0 I. specialize (N0 _ I).
 eapply Permutation_in; [apply Permutation_app_head;exact (Permutation_sym Pm)|exact N0].
Qed.
Theorem theorem93_direct l r s t :
 good_rule l r -> term_step l r s t -> graph_step l r s t.
Proof. intros G T. apply forget_witnesses,theorem93_graph;auto. Qed.

(* Reconstruct all the auxiliary readings used in the converse from
   a single global traversal. The budget is the number of vertices. *)
Fixpoint unroll (G:W.Drag) (n i:nat) : tree :=
 match n with
 | 0 => spr 0
 | S n => roll (W.lbl G i) (map (unroll G n) (W.exits G i))
 end.
Fixpoint tour (G:W.Drag) (n i:nat) : list nat :=
 match n with
 | 0 => []
 | S n => i :: flat_map (tour G n) (W.exits G i)
 end.

Lemma enough G :
 (forall t i l, view (shape G) t i l -> forall n, length l <= n ->
     unroll G n i=t /\ tour G n i=l) /\
 (forall f h k, views (shape G) f h k -> forall n, length k <= n ->
     kids (map (unroll G n) h)=f /\ flat_map (tour G n) h=k).
Proof.
 apply two_ind.
 - intros a i L E [|n] D;simpl in *; [lia|]. rewrite L,E; auto.
 - intros a i f h l L E F IH [|n] D; simpl in *; [lia|].
   rewrite L,E. destruct (IH n ltac:(lia)) as [X Y]. unfold roll. now rewrite X,Y.
 - auto.
 - intros t i l f h k V X F Y n D. rewrite length_app in D.
   destruct (X n ltac:(lia)),(Y n ltac:(lia)). simpl. split;congruence.
Qed.

Lemma subtrees A :
 (forall t i l, view A t i l -> forall x, In x l ->
   exists q u, view A q x u /\ length u<=length l /\ (NoDup l -> NoDup u)) /\
 (forall f h k, views A f h k -> forall x, In x k ->
   exists q u, view A q x u /\ length u<=length k /\ (NoDup k -> NoDup u)).
Proof.
 apply two_ind.
 - intros a i L E x [<-|[]]. exists (spr a),[i]. split; [constructor|];auto.
 - intros a i f h l L E F IH x [<-|X].
   + exists (op a f),(i::l). split; [econstructor|];eauto.
   + destruct (IH _ X) as (q&u&U&B&D). exists q,u. simpl. rewrite NoDup_cons_iff. split;auto. split;[lia|tauto].
 - intros x [].
 - intros t i l f h k V X F Y x Z. rewrite length_app. apply in_app_iff in Z.
   destruct Z as [Z|Z]; [destruct (X _ Z) as (q&u&U&B&D)|destruct (Y _ Z) as (q&u&U&B&D)];
   exists q,u;rewrite nd_parts; repeat split;try lia;tauto.
Qed.


Definition vals G := unroll G (length (W.names G)).
Definition visits G := tour G (length (W.names G)).
Lemma reading_data G t i (E:encoded G t i) :
 vals G i=t /\ Permutation (visits G i) (W.names G) /\
 (forall x, Sg.live G x ->
   vals G x = roll (W.lbl G x) (map (vals G) (W.exits G x)) /\
   visits G x = x :: flat_map (visits G) (W.exits G x) /\ NoDup (visits G x)).
Proof.
 destruct E as [l [V [P [N R]]]]. pose proof (Permutation_length P) as L.
 destruct (proj1 (enough G) _ _ _ V (length (W.names G)) ltac:(lia)) as [U M].
 split; [exact U|]. split; [unfold visits; now rewrite M|].
 intros x X. destruct (proj1 (subtrees _) _ _ _ V x (Permutation_in x (Permutation_sym P) X))
   as (q&u&Q&B&D).
 destruct (proj1 (enough G) _ _ _ Q (length (W.names G)) ltac:(lia)) as [Y Z].
 destruct (proj1 (enough G) _ _ _ Q (S (length (W.names G))) ltac:(lia)) as [Y' Z'].
 unfold vals,visits. rewrite Y,Z. split;[symmetry;exact Y'|].
 split;[symmetry;exact Z'|]. apply D; exact (Permutation_NoDup (Permutation_sym P) N).
Qed.
Lemma measure_in {T} (f:T->list nat) l x :
 In x l -> length (f x)<=length (flat_map f l).
Proof.
 induction l as [|a l IH]; simpl;[tauto|]. rewrite length_app.
 intros [<-|I]; [lia|specialize (IH I);lia].
Qed.
Definition reading_of G t i (E:encoded G t i) : reading G.
Proof.
 refine {|value := vals G; height:=fun x => length (visits G x)|}.
 - intros x X. exact (proj1 (proj2 (proj2 (reading_data E)) x X)).
 - intros x y X Y. rewrite (proj1 (proj2 (proj2 (proj2 (reading_data E)) x X))).
   simpl. pose proof (measure_in (visits G) (W.exits G x) y Y); lia.
Defined.



Lemma parent_unique {T} (f:T->list nat) l x y z :
 NoDup (flat_map f l) -> In x l -> In y l -> In z (f x) -> In z (f y) -> x=y.
Proof.
 induction l as [|a l IH]; simpl; [tauto|].
 rewrite nd_parts. intros [_ [N D]] [<-|X] [E|Y] J K; try congruence.
 - exfalso. apply (D _ J), in_flat_map. eauto.
 - subst. exfalso. apply (D _ K), in_flat_map. eauto.
 - auto.
Qed.

Lemma heads_partition G t i (E:encoded G t i) :
 Permutation (i::W.heads G) (W.names G) /\ NoDup (i::W.heads G).
Proof.
 destruct E as (l&V&P&N&R).
 assert (H:Permutation (i::W.heads G) (W.names G)).
 { eapply Permutation_trans;[apply perm_skip;unfold W.heads;apply Permutation_flat_map;exact (Permutation_sym P)|].
   eapply Permutation_trans; [exact (proj1 (balance _) _ _ _ V)|exact P]. }
 split; [auto|]. exact (Permutation_NoDup (Permutation_sym H) N).
Qed.

Lemma endpoint_of A i t (E:encoded (W.wired (src A) (bd A)) t i)
 (F:forall x, live_out A x -> value (photo A) x = vals (W.wired (src A) (bd A)) x) :
 inhabited (endpoint A i t).
Proof.
 set (G:=W.wired (src A) (bd A)) in *.
 destruct (reading_data E) as [R [P L]].
 destruct (heads_partition E) as [H N]. apply NoDup_cons_iff in N as [N D].
 assert (I:live_out A i) by (apply (Permutation_in i H);now left).
 constructor. refine {|tree_head:=I;walk:= visits G|}.
 - unfold val. rewrite W.unchanged, F;auto. exact (proj2 (proj1 (alive A i) I)).
 - intros x X. exact (proj1 (proj2 (L x X))).
 - intros x X. exact (Permutation_in x (Permutation_sym P) X).
 - intros x X. exact (proj2 (proj2 (L x X))).
 - intros x [X Y]. apply N. unfold W.heads. apply in_flat_map. eauto.
 - intros x X T. destruct (Permutation_in x (Permutation_sym H) X) as [J|Y];[congruence|].
   apply in_flat_map in Y as [u U]. exists u;exact U.
 - intros x y z [X P1] [Y P2]. exact (@parent_unique _ _ _ _ _ _ D X Y P1 P2).
Qed.

Lemma reach G :
 (forall t i l, view (shape G) t i l -> incl l (W.names G) ->
    forall x, In x l -> x=i \/ path G i x) /\
 (forall f h k, views (shape G) f h k -> incl k (W.names G) ->
    forall x, In x k -> exists j, In j h /\ (x=j \/ path G j x)).
Proof.
 apply two_ind.
 - intros a i L E N x [<-|[]]; auto.
 - intros a i f h l L E F IH N x [<-|X]; [auto|].
   assert (M:incl l (W.names G)) by (intros y Y;apply N;now right).
   assert (I:Sg.live G i) by (apply N;now left).
   destruct (IH M _ X) as (j&J&[->|P]); right; simpl in E; rewrite <- E in J;
     eauto using child,longer.
 - intros _ x [].
 - intros t i l f h k V X F Y N x J. apply in_app_iff in J as [J|J].
   + exists i. split; [now left|]. apply X; auto. intros y Z; apply N,in_app_iff;auto.
   + assert (M:incl k (W.names G)) by (intros y Z;apply N,in_app_iff;auto).
     destruct (Y M _ J) as [j [I A]]. exists j;split;[now right|auto].
Qed.
Definition test (P:W.Drag) (x:nat) :=
 if in_dec Nat.eq_dec x (W.names P) then true else false.
Lemma test_true P x : test P x=true <-> Sg.live P x.
Proof. unfold Sg.live,Sg.verts,test. destruct (in_dec _ _ _);intuition congruence. Qed.
Lemma test_false P x : test P x=false <-> ~Sg.live P x.
Proof. unfold Sg.live,Sg.verts,test. destruct (in_dec _ _ _);intuition congruence. Qed.
Lemma enc_in P t i : encoded P t i -> Sg.live P i.
Proof.
 intros (l&V&B&_). apply (Permutation_in i B). exact (contains V).
Qed.

(* The sum's pattern component inherits its old reading and paths. *)
Lemma pattern_of P C G w i p A
 (D:product_data G C P w i) (E:encoded P p i)
 (H:hd A=i) (S:src A=G) (M:member A=test P) :
 inhabited (pattern A p).
Proof.
 pose proof (proj1 D) as U. subst i G. constructor.
 refine {|original:=vals P|}.
 - exact (proj1 (reading_data E)).
 - intros x [_ X]. rewrite M in X. apply test_true in X.
   destruct (W.part_left U x X) as [Y Z]. rewrite Y,Z.
   exact (proj1 (proj2 (proj2 (reading_data E)) x X)).
 - intros x [_ X]. rewrite M in X. apply test_true in X.
   destruct E as (l&V&B&_). eapply (proj1 (reach _) _ _ l).
   + eapply (proj1 (transport _ _));[exact V|].
     intros y I. destruct (W.part_left U y (Permutation_in _ B I));simpl;auto.
   + intros y Y. apply (W.either_side U),or_introl. eapply Permutation_in;eauto.
   + exact (Permutation_in x (Permutation_sym B) X).
Qed.


Definition represents (A:side) P G w i :=
    src A=G /\ bd A=w /\ hd A=i /\ member A=test P.
Lemma realize_side P C G w i p a s
 (O:Sg.graph_ok P) (K:Sg.graph_ok C)
 (D:product_data G C P w i) (E:encoded P p i)
 (F:encoded (W.wired G w) s a) :
 exists A, represents A P G w i /\ inhabited (pattern A p) /\ inhabited (endpoint A a s).
Proof.
 destruct D as (U&Q&X&R&Z&L&T&Y&B).
 assert (N:test P i = true) by (apply test_true;exact (enc_in E)).
 assert (H:Sg.live G i) by (apply (W.either_side U);left;exact (enc_in E)).
 assert (J:forall u v, Sg.live G u -> In v (W.exits G u) -> test P u=test P v).
 { intros u v I V. apply (W.either_side U) in I. destruct I as [I|I].
   - rewrite (proj2 (W.part_left U u I)) in V.
     rewrite (proj2 (test_true _ _) I). symmetry. apply test_true.
     exact (Sg.closed_args O u v I V).
   - rewrite (proj2 (W.part_right U u I)) in V.
     pose proof (Sg.closed_args K u v I V) as W0.
     assert (A:test P u=false) by (apply test_false;intro M;exact (X u M I)).
     rewrite A. symmetry; apply test_false;intro M;exact (X v M W0). }
 assert (A:forall u v, w u=Some v -> if test P u then test P v=false else v=i).
 { intros u v V. destruct (test P u) eqn:I.
   - apply test_true in I. apply test_false. intro M; exact (X v M (Y u v I V)).
   - apply test_false in I. apply (B u v); auto.
     destruct (proj1 (W.either_side U u) (proj1 (@W.typed G w (proj1 L) u v V))); tauto. }
 set (S:={|src:=G;bd:=w;member:=test P;hd:=i;yes:=N;ok:=Q;legal:=L;coh:=T;
      photo:=reading_of F;head_in:=H;same_part:=J;boundary:=A|}).
 exists S. split;[repeat split;auto|]. split.
 - apply (@pattern_of P C G w i p S);try reflexivity;auto. unfold product_data;tauto.
 - apply (@endpoint_of S a s F). intros; reflexivity.
Qed.
Lemma represented_context A P C G w i :
 represents A P G w i -> product_data G C P w i ->
 forall x, ctx A x <-> Sg.live C x.
Proof.
 intros (H&_&_&H2) [U [_ [X _]]] x.
 unfold ctx. rewrite H,H2, test_false. unfold Sg.live,Sg.verts; rewrite (W.either_side U).
 specialize (X x). tauto.
Qed.

Lemma lift_ctx G C P (U:W.union_data P C G) (O:Sg.graph_ok C) :
 forall x, Sg.live C x -> Sg.bisim G C x x.
Proof.
 intros x X. exists (fun y z => y=z /\ Sg.live C z). split;[|auto].
 intros y z [-> Z]. destruct (W.part_right U z Z) as [L V].
 split;[apply (W.either_side U);auto|]. split;[auto|]. split;[exact L|].
 unfold Sg.args. rewrite V. apply Sg.all_diagonal.
 intros y Y. split;[auto|exact (Sg.closed_args O z y Z Y)].
Qed.
Lemma compatibility A B P Q C G H w w' i j
 (O:Sg.graph_ok C)
 (X:represents A P G w i) (Y:represents B Q H w' j)
 (D:product_data G C P w i) (F:product_data H C Q w' j)
 (E:forall x, In x (W.names C) -> (w x=None <-> w' x=None))
 (M:context_agreements P Q C w w') : compatible A B.
Proof.
 pose proof (represented_context X D) as I. pose proof (represented_context Y F) as J.
 destruct X as (S&T&_&L),Y as (V&U&_&R). constructor.
 - intro x;rewrite I,J. tauto.
 - intros x Z. apply I in Z. rewrite S,V.
   destruct (W.part_right (proj1 D) x Z),(W.part_right (proj1 F) x Z). split;congruence.
 - intros x Z. apply I in Z. rewrite T,U. auto.
 - intros x y a [_ [N K]] [_ [N' K']].
   rewrite L in N;rewrite R in N'. apply test_true in N,N'.
   rewrite S,(proj1 (W.part_left (proj1 D) x N)) in K.
   rewrite V,(proj1 (W.part_left (proj1 F) y N')) in K'.
   rewrite S,V,T,U. destruct (M _ _ _ N N' K K') as [Z|(u&v&A0&B0&Z)]; [auto|].
   right;exists u,v. split;[auto|]. split;[auto|].
   destruct (Sg.bisim_step Z) as [P0 [Q0 _]].
   eapply Sg.bisim_trans; [exact (lift_ctx (proj1 D) O u P0)|].
   eapply Sg.bisim_trans; [exact Z|apply Sg.bisim_sym;exact (lift_ctx (proj1 F) O v Q0)].
Qed.

(* A common-context step uses the same graph predicate in both directions. *)
Theorem lemma94_direct l r s t : good_rule l r -> graph_step l r s t -> term_step l r s t.
Proof.
 intros Rule (d&P&Q&C&G&H&w&w'&i&j&a&b&Sp&K&O&U&E&F&_&D&D'&T&M&L&R).
 destruct (realize_side O K D E L) as (A&X&[I]&[V]).
 destruct (realize_side U K D' F R) as (B&Y&[J]&[Z]).
 exact (@lemma94_graph A B (compatibility K X Y D D' T M) d l r I J a b s t V Z Rule).
Qed.

Theorem graph_correspondence l r s t :
 good_rule l r -> (term_step l r s t <-> graph_step l r s t).
Proof. intro H. split; auto using theorem93_direct,lemma94_direct. Qed.



(* Standalone product for a redex at the root, with no context sprout. *)
Definition standalone A i h u v := graph A (i::h) (u++v).
Lemma root_board A i h u v b p z
 (P:view A p i u) (F:views A (kids (inventory b p)) h v)
 (D:NoDup (u++v)) (Fresh:clean_supply b root p z) :
 let G:=standalone A i h u v in
 exists w:W.Board, W.valid G w /\ Sg.coherent G w /\
   attached G w A b u h /\ (forall x, In x v -> w x=None) /\
   encoded (W.wired G w) (inst (read b) p) (W.rho G w i).
Proof.
 intro G. destruct Fresh as [C [_ [N Z]]].
 assert (L:views A (join p (kids (inventory b p))) (i::h) (u++v)) by now constructor.
 pose proof (Permutation_NoDup (Permutation_sym (proj2 (balance _) _ _ _ L)) D) as ND.
 apply nd_parts in ND as [H _]. apply NoDup_cons_iff in H as [_ H].
 destruct (proj1 (nd_parts _ _) D) as [U [V R]].
 assert (E:length (ports A b u) = length h).
 { rewrite <- (@view_size _ _ _ _ F), <- (proj1 (ports_read _ b) _ _ _ P),length_map. auto. }
 destruct (board_of (NoDup_filter _ U) H E) as (w&T&Free&Inj&O).
 assert (used:forall x y, w x=Some y -> In x (ports A b u)).
 { intros x y Y. destruct (in_dec Nat.eq_dec x (ports A b u));auto.
   rewrite (Free _ n) in Y;discriminate. }
 assert (Inactive:forall x, In x v -> w x=None).
 { intros x X. apply Free. intro B. apply filter_In in B. exact (R _ (proj1 B) X). }
 assert (Ch:W.chain_ok G w).
 { split.
   - intros x y Y. pose proof (used _ _ Y) as B. apply filter_In in B as [X M].
     destruct (variable_port _ _ _ M) as (a&t&K&_). unfold G,standalone,W.sprout;simpl.
     pose proof (@hsubset _ _ _ _ F _ (O x y Y)).
     rewrite !in_app_iff. firstorder.
   - intros x B. inversion B;subst.
     + match goal with A0:w x=Some x |- _ =>
         rewrite (Inactive x (@hsubset _ _ _ _ F _ (O x x A0))) in A0;discriminate end.
     + match goal with A0:w x=Some ?y, B0:W.reaches w ?y x |- _ =>
         pose proof (Inactive y (@hsubset _ _ _ _ F _ (O x y A0)));inversion B0;congruence end. }
 assert (Valid:W.valid G w).
 { split; [exact Ch|]. eapply capacity; [exact L|exact D|exact Ch|exact Inj|].
   intros;right;eauto. }
 assert (At:attached G w A b u h).
 { split;[|auto]. intros x X. destruct (active A b x) eqn:B; simpl.
   - assert (M:In x (ports A b u)) by (apply filter_In;auto).
     destruct (assigned w T x M) as [y [_ Y]]. unfold W.keep;now rewrite Y.
   - apply W.kept,Free. intro Y;apply filter_In in Y;congruence || firstorder congruence. }
 assert (Eta:shape G=A) by (unfold G,standalone;destruct A;reflexivity).
 exists w. split;[exact Valid|]. split.
 - apply (@coherent G w b z i); [exact (forest_ok L D)|auto|].
   intros x a X B. change (mark A x=inr a) in B. change (In x (u++v)) in X.
   apply in_app_iff in X as [X|X].
   + destruct (Nat.eq_dec a z);[subst a;exfalso;exact (N (proj2 (proj1 (leaves A) _ _ _ P x z X B)))|].
     pose proof (proj1 At x X) as M. unfold active in M. rewrite B in M.
     destruct (b a) as [t|] eqn:Ba; [|now apply W.kept].
     assert (R1:In x (ports A b u)) by (apply filter_In;split;auto;unfold active;now rewrite B,Ba).
     pose proof (proj1 (ports_read A b) _ _ _ P) as Map.
     pose proof F as F0. rewrite <-Map in F0.
     destruct (@get_payload A b _ _ _ w F0 T x R1) as (y&l&Y&Q&V0).
     unfold payload,read in Q. rewrite B,Ba in Q.
     exists y; split;[exact Y|]. split.
     * exists l. split; [now rewrite Eta|]. apply incl_appr;auto.
     * rewrite (@W.rho_step _ _ _ _ Ch Y), W.unchanged by eauto using contains.
       exists l. split.
       -- eapply (proj1 (transport _ _));[exact Q|]. intros r K. split;auto.
          simpl. rewrite <- (map_id (sons A r)) at 1. apply map_ext_in.
          intros j J. symmetry. apply W.unchanged,Inactive.
          exact (Sg.closed_args (forest_ok F V) r j (V0 r K) J).
       -- intros j J. apply W.alive. split;auto. simpl. apply in_app_iff;auto.
   + destruct (@passive _ _ _ _ F x a X B) as (t&J&J').
     destruct (Nat.eq_dec a z); [subst a;exfalso;exact (Z _ J J')|].
     rewrite (C a);[auto|right;eauto].
 - split;[exact At|]. split;[auto|].
   destruct (proj1 (@graft A G w b Eta) _ _ _ P _ _ At
      (@preserve A G w h v _ Eta F Inactive)) as (k&K&K0).
   eapply result;[exact L|exact D|exact Valid|exact K|].
   rewrite filter_app,(all_keep w v Inactive). auto.
Qed.


Definition top K := match K with root=>true | _=>false end.
Definition placement p s K b :=
 exists A i h u v z (w:W.Board),
   view A p i u /\ views A (kids (inventory b p)) h v /\ clean_supply b K p z /\
   (forall x, In x v -> w x=None) /\
   if top K then
     let G:=standalone A i h u v in
     NoDup (u++v) /\ W.valid G w /\ Sg.coherent G w /\
     attached G w A b u h /\ encoded (W.wired G w) s (W.rho G w i)
   else
     exists o k, let G:=world A o i h k u v in
     NoDup (k++u++v) /\ view A (fill K (spr z)) o k /\ W.valid G w /\ Sg.coherent G w /\
     attached G w A b u h /\ attached G w A (hole z (inst (read b) p)) k [i] /\
     encoded (W.wired G w) s (W.rho G w o).
Lemma top_read K x : top K=true -> fill K x=x.
Proof. destruct K;[auto|discriminate]. Qed.

Lemma place p s K b : product b K p s (inventory b p) -> placement p s K b.
Proof.
 rewrite product_spec. intros [D [-> _]].
 destruct (finite_names (outside K++vars p++flat_map vars (inventory b p))) as [z Z].
 assert (Fresh: ~In z (outside K++vars p++flat_map vars (inventory b p))).
 { intro I. specialize (Z z I);lia. }
 rewrite !in_app_iff, in_flat_map in Fresh.
 assert (Fp:clean_supply b K p z) by (unfold clean_supply;firstorder).
 destruct (allocate_parts (fill K (spr z)) p (spr 0) (inventory b p))
    as (A&o&i&j&k&u&v&h&m&N&O&U&V&M).
 assert (Nl:NoDup (k++u++m)).
 { rewrite app_assoc. apply (omit (k++u) v m). now rewrite <-app_assoc. }
 unfold placement. exists A,i,h,u,m,z. destruct (top K) eqn:E.
 - assert (Fresh0:clean_supply b root p z) by (destruct K; [auto|discriminate]).
   pose proof (proj1 (proj2 (proj1 (nd_parts _ _) Nl))) as Nu.
   destruct (root_board U M Nu Fresh0) as (w&L&C&T&B&R).
   exists w. rewrite (top_read K _ E). repeat first [assumption|split].
 - destruct (realize O U M Nl Fp) as (w&(L&C&_&_&B&R)&T&Q).
   exists w. split;[auto|]. split;[auto|]. split;[auto|]. split;[auto|].
   exists o,k. repeat first [assumption|split].
Qed.
Lemma unique_read G i t t' : encoded G t i -> encoded G t' i -> t=t'.
Proof. intros E F. rewrite <- (proj1 (reading_data E)), <- (proj1 (reading_data F)); auto. Qed.
Lemma placement_value p s K b :
 placement p s K b -> s=fill K (inst (read b) p).
Proof.
 intros (A&i&h&u&v&z&w&P&F&[C [N _]]&Inactive&B).
 destruct (top K) eqn:E.
 - rewrite (top_read K _ E). set (G:=standalone A i h u v) in *.
   destruct B as (D&L&_&T&R).
   assert (Eta:shape G=A) by (unfold G,standalone;destruct A;reflexivity).
   destruct (proj1 (@graft A G w b Eta) _ _ _ P _ _ T
      (@preserve A G w h v _ Eta F Inactive)) as (k&Y&Z).
   eapply unique_read;[exact R|].
   eapply result; [eapply more;[exact P|exact F]|exact D|exact L|exact Y|].
   rewrite filter_app,(all_keep w v Inactive). auto.
 - destruct B as (o&k&D&O&L&_&T&J&R).
   set (G:=world A o i h k u v) in *.
   assert (Eta:shape G=A) by (unfold G,world;destruct A;reflexivity).
   destruct (proj1 (@graft A G w b Eta) _ _ _ P _ _ T
      (@preserve A G w h v _ Eta F Inactive)) as (l&Y&Z).
   set (q:=inst (read b) p) in *. destruct (one_hole K z q N) as [V M].
   assert (O1:views (shape (W.wired G w)) (kids (inventory (hole z q) (fill K (spr z)))) (map (W.rho G w) [i]) l).
   { rewrite M. replace l with (l++[]) at 1 by apply app_nil_r. constructor; auto using no_trees. }
   destruct (proj1 (@graft A G w (hole z q) Eta) _ _ _ O _ _ J O1) as (k'&U'&L1).
   rewrite V in U'. eapply unique_read; [exact R|].
   eapply result; [eapply more;[exact O|eapply more;[exact P|exact F]]|exact D|exact L|exact U'|].
   rewrite !filter_app,(all_keep w v Inactive). eapply Permutation_trans; [exact L1|].
   apply Permutation_app_head; auto.
Qed.

Theorem lemma92_direct p s K : internal p -> fresh p s ->
 ( (exists u, s = fill K (inst u p)) <->
   exists u, (forall x y, In x (vars p) -> In y (vars (u x)) -> In y (vars s))
       /\ placement p s K (all_bound p u)).
Proof.
 intros H N. split.
 - intros E. apply (lemma92 p s K H N) in E as [u [M D]].
   exists u; split;[auto|]. apply place. apply product_spec in D.
   apply product_spec. destruct D as [C [X Y]]. rewrite Y in C. auto.
 - intros [u [_ D]]. exists (read (all_bound p u)). now apply placement_value.
Qed.



End NamedTrees.
