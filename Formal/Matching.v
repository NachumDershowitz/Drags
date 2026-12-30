(* Root occurrence assignments for Lemmas 51 and 57. *)
From Coq Require Import List Arith Lia Bool Sorting.Permutation.
Require Import Sharing Category Sums QuotientMap.
Import ListNotations.
Set Implicit Arguments.

Definition pin_eq (p q:pin) : {p=q}+{p<>q}.
Proof. decide equality; apply Nat.eq_dec. Defined.
Definition rootrow D x := map (Iroot x) (seq 0 (roots D x)).
Definition edgerow D x := map (Iedge x) (seq 0 (length (args D x))).
Definition edges D := flat_map (edgerow D) (verts D).
Definition rts D := flat_map (rootrow D) (verts D).
Definition pins D := edges D ++ rts D.
Definition entering D x := filter (fun p=>head D p =? x) (edges D).
Lemma edge_row D x p :
  In p (edgerow D x) <-> exists i, p=Iedge x i /\ i < length (args D x).
Proof.
  unfold edgerow. rewrite in_map_iff. split.
  - intros [i [<- A]]. apply in_seq in A. exists i. split; auto; lia.
  - intros [i [-> A]]. exists i. rewrite in_seq. split; auto; lia.
Qed.
Lemma root_row D x p :
  In p (rootrow D x) <-> exists i, p=Iroot x i /\ i < roots D x.
Proof.
  unfold rootrow. rewrite in_map_iff. split.
  - intros [i [<- A]]. apply in_seq in A. exists i. split; auto; lia.
  - intros [i [-> A]]. exists i. rewrite in_seq. split; auto; lia.
Qed.
Lemma edges_spec D p : In p (edges D) <-> valid D p /\ is_edge p.
Proof.
  unfold edges. rewrite in_flat_map. split.
  - intros (x & X & V). apply edge_row in V. destruct V as (i & -> & I).
    split; [split|]; auto. exact Logic.I.
  - destruct p as [x i|x i]; intros [[X I] R]; [|contradiction].
    exists x. split; auto. apply edge_row. eauto.
Qed.
Lemma rts_spec D p : In p (rts D) <-> valid D p /\ is_root p.
Proof.
  unfold rts. rewrite in_flat_map. split.
  - intros (x & X & V). apply root_row in V. destruct V as (i & -> & I).
    split; [split|]; auto. exact Logic.I.
  - destruct p as [x i|x i]; intros [[X I] R]; [contradiction|].
    exists x. split; auto. apply root_row. eauto.
Qed.
Lemma pins_spec D p : In p (pins D) <-> valid D p.
Proof.
  unfold pins. rewrite in_app_iff,edges_spec,rts_spec.
  destruct p; simpl; tauto.
Qed.
Lemma entering_spec D x p :
  In p (entering D x) <-> valid D p /\ is_edge p /\ head D p=x.
Proof. unfold entering. rewrite filter_In,edges_spec,Nat.eqb_eq. tauto. Qed.

Lemma rows_unique (f:nat -> list pin) (l:list nat) :
   NoDup l -> (forall x, NoDup (f x)) ->
   (forall x y p, In p (f x) -> In p (f y) -> x=y) ->
   NoDup (flat_map f l).
Proof.
  induction 1 as [|x l N D IH]; intros h k; simpl; [constructor|].
  apply NoDup_app; auto. intros p P L. apply in_flat_map in L.
  destruct L as (y & Y & M). specialize (k x y p P M). congruence.
Qed.
Lemma row_unique (f:nat -> pin) n :
  (forall i j, f i=f j -> i=j) -> NoDup (map f (seq 0 n)).
Proof.
  intro H. induction (seq_NoDup n 0); simpl; constructor; auto.
  intro X. apply in_map_iff in X. destruct X as (i & E & I).
  apply H in E. congruence.
Qed.
Lemma edges_unique D (d:graph_ok D) : NoDup (edges D).
Proof.
  apply rows_unique; [apply once;auto| |].
  - intro x. apply row_unique; congruence.
  - intros x y p. rewrite !edge_row. intros [i [E _]] [j [F _]]. congruence.
Qed.
Lemma rts_unique D (d:graph_ok D) : NoDup (rts D).
Proof.
  apply rows_unique; [apply once;auto| |].
  - intro x. apply row_unique; congruence.
  - intros x y p. rewrite !root_row. intros [i [E _]] [j [F _]]. congruence.
Qed.
Lemma pins_unique D (d:graph_ok D) : NoDup (pins D).
Proof.
  apply NoDup_app; [apply edges_unique|apply rts_unique|]; auto.
  intros p H I. apply edges_spec in H. apply rts_spec in I. destruct p; simpl in *; tauto.
Qed.


Lemma edges_heads G : map (head G) (edges G) = Wiring.heads G.
Proof.
  unfold edges,Wiring.heads,verts.
  induction (Wiring.names G) as [|x l IH]; simpl; auto.
  rewrite map_app,IH. f_equal. unfold edgerow. rewrite map_map.
  apply nth_ext with (d:=0) (d':=0).
  - rewrite length_map,length_seq. reflexivity.
  - intros i I. rewrite length_map,length_seq in I.
    erewrite nth_indep with (d':=nth 0 (args G x) 0) by (rewrite length_map,length_seq;auto).
    change (nth i (map (fun y=>nth y (args G x) 0) (seq 0 (length (args G x))))
              ((fun y=>nth y (args G x) 0) 0)=nth i (args G x) 0).
    rewrite map_nth,seq_nth;auto.
Qed.
Lemma entering_count G v : length (entering G v) = Wiring.pred G v.
Proof.
  unfold Wiring.pred,entering. rewrite <- edges_heads.
  induction (edges G) as [|p l IH]; simpl; auto.
  destruct (head G p =? v) eqn:E; [apply Nat.eqb_eq in E|apply Nat.eqb_neq in E]; simpl; destruct (Nat.eq_dec (head G p) v); congruence.
Qed.

Definition inb (l:list pin) p := if in_dec pin_eq p l then true else false.
Lemma inb_spec l p : inb l p=true <-> In p l.
Proof. unfold inb. destruct in_dec; intuition discriminate. Qed.
Lemma inb_false l p : inb l p=false <-> ~In p l.
Proof. unfold inb. destruct in_dec; intuition discriminate. Qed.
Definition fixed_edges D v :=
  match label D v with inl _ => entering D v | inr _ => [] end.
Definition pool D T v :=
  rootrow T v ++ filter (fun p=>negb (inb (fixed_edges D v) p)) (entering T v).
Lemma pool_unique D T v (t:graph_ok T) : NoDup (pool D T v).
Proof.
  apply NoDup_app.
  - apply row_unique;congruence.
  - apply NoDup_filter,NoDup_filter,edges_unique; auto.
  - intros p A B. apply root_row in A. apply filter_In in B.
    destruct A as [i [-> _]], B as [E _]. apply entering_spec in E.
    destruct E as [_ [F _]]. contradiction.
Qed.
Lemma pool_spec D T v p (V:live T v) :
  In p (pool D T v) <-> valid T p /\ head T p = v /\ ~In p (fixed_edges D v).
Proof.
  unfold pool. rewrite in_app_iff,root_row,filter_In,entering_spec,negb_true_iff,inb_false.
  split.
  - intros [[i [-> I]]|[[B [E H]] N]]; [|tauto].
    split; [split;auto|]. split; [auto|]. unfold fixed_edges.
    destruct (label D v); [rewrite entering_spec; simpl|simpl];tauto.
  - destruct p as [x i|x i]; intros [A [E N]].
    + right. split; auto. split; auto. split; [exact Logic.I|auto].
    + simpl in E. subst x. left. exists i. split;[auto|exact (proj2 A)].
Qed.
Lemma pool_count D T v (d:graph_ok D) (t:graph_ok T)
  (sub:incl (fixed_edges D v) (entering T v)) :
  length (pool D T v) + length (fixed_edges D v) = deg T v.
Proof.
  assert (P:Permutation (filter (inb (fixed_edges D v)) (entering T v)) (fixed_edges D v)).
  { apply NoDup_Permutation.
    - apply NoDup_filter,NoDup_filter,edges_unique; auto.
    - unfold fixed_edges. destruct (label D v); [apply NoDup_filter,edges_unique;auto|constructor].
    - intro p. rewrite filter_In,inb_spec. split; [tauto|intro H;split;auto]. }
  pose proof (filter_length (inb (fixed_edges D v)) (entering T v)) as E.
  rewrite (Permutation_length P),entering_count in E.
  unfold pool,deg,rootrow. rewrite length_app,length_map,length_seq. lia.
Qed.


Record layout D T h : Prop := {
  reaches_vertex : forall x, live D x -> live T (h x);
  keeps_vertex : forall x, internal D x ->
    h x=x /\ label T x = label D x /\ args T x = map h (args D x);
  sends_sprouts : forall x y a, live D x -> live D y ->
    label D x=inr a -> label D y=inr a -> bisim T T (h x) (h y)
}.
Definition demand D (h:nat->nat) v x := if h x =? v then roots D x else 0.
Definition total D h v := weight (verts D) (demand D h v).
Definition place D h x j := before (verts D) (demand D h (h x)) x+j.
Definition assigned D T h : cmap :=
 (h, fun p=> match p with
   | Iedge u i => Iedge u i
   | Iroot x j => nth (place D h x j) (pool D T (h x)) (Iroot 0 0)
   end).
Definition budget D T h :=
 forall v, live T v -> total D h v + length (fixed_edges D v) <= deg T v.

Section Assignment.
Context {D T:graph} {h:nat->nat}.
Hypotheses (d:graph_ok D) (t:graph_ok T) (A:layout D T h) (B:budget D T h).
Let f := assigned D T h.

Lemma transferred_edge p : valid D p -> is_edge p ->
  valid T p /\ head T p=h (head D p).
Proof.
  intros V E. destruct p as [x j|x j]; [|contradiction].
  pose proof (edge_int d V) as X. destruct V as [Y I].
  destruct (keeps_vertex A X) as [F [L P]]. split.
  - split; [rewrite <- F; exact (reaches_vertex A x Y)|].
    rewrite P,length_map;auto.
  - simpl. rewrite P, nth_indep with (d':=h 0) by (rewrite length_map;auto).
    apply map_nth.
Qed.
Lemma fixed_sub v : incl (fixed_edges D v) (entering T v).
Proof.
  intros p P. unfold fixed_edges in P. destruct (label D v) as [a|a] eqn:L; [|contradiction].
  apply entering_spec in P. destruct P as [V [E J]].
  destruct (transferred_edge p V E) as [U H].
  assert (X:internal D v).
  { split; [rewrite <- J;now apply head_in|eauto]. }
  rewrite J,(proj1 (keeps_vertex A X)) in H.
  apply entering_spec. auto.
Qed.
Lemma slot x j : valid D (Iroot x j) ->
    place D h x j < length (pool D T (h x)).
Proof.
  intros [X J]. pose proof (B _ (reaches_vertex A x X)) as L.
  pose proof (pool_count _ d t (fixed_sub (h x))) as Z.
  assert (M:j < demand D h (h x) x) by (unfold demand;now rewrite Nat.eqb_refl).
  pose proof (@offset_bound (verts D) (demand D h (h x)) x j X M) as I.
  unfold place,total in *. lia.
Qed.
Lemma assigned_root x j (R:valid D (Iroot x j)) :
   valid T (ci f (Iroot x j)) /\ head T (ci f (Iroot x j)) = h x /\
   ~ In (ci f (Iroot x j)) (fixed_edges D (h x)).
Proof.
  apply (proj1 (@pool_spec D T (h x) _ (reaches_vertex A x (proj1 R)))).
  apply nth_In. apply slot. assumption.
Qed.
Lemma assigned_arrow : arrow D T f.
Proof.
  constructor.
  - exact (reaches_vertex A).
  - intros x X. change (label T (h x)=label D x /\ args T (h x)=map h (args D x)).
    destruct (keeps_vertex A X) as [K [I E]]. rewrite K. auto.
  - intros x j e. change (Iedge x j=Iedge (h x) j).
    rewrite (proj1 (keeps_vertex A (edge_int d e))); auto.
  - intros [x j|x j] e.
    + exact (proj1 (transferred_edge _ e Logic.I)).
    + exact (proj1 (assigned_root e)).
  - intros [x j|x j] e.
    + exact (proj2 (transferred_edge _ e Logic.I)).
    + exact (proj1 (proj2 (assigned_root e))).
  - exact (sends_sprouts A).
Qed.
Lemma assigned_weak : weak D f.
Proof.
  split.
  - intros x y X Y. change (h x=h y -> x=y).
    rewrite (proj1 (keeps_vertex A X)),(proj1 (keeps_vertex A Y));auto.
  - split.
    + intros [x j|x j] [y k|y k] V W E F L; try contradiction.
      pose proof (proj1 (proj2 (assigned_root V))) as J.
      pose proof (proj1 (proj2 (assigned_root W))) as K.
      assert (H:h y=h x) by congruence.
      pose proof (slot V) as R. pose proof (slot W) as S.
      unfold f,ci,assigned,place in L; simpl in L. unfold place in R,S. rewrite H in S,L.
      pose proof ((proj1 (NoDup_nth _ (Iroot 0 0)) (pool_unique D (h x) t)) _ _ R S L) as P.
      destruct V as [X M],W as [Y N].
      assert (Q:j<demand D h (h x) x) by (unfold demand;now rewrite Nat.eqb_refl).
      assert (U:k<demand D h (h x) y) by (unfold demand;now rewrite H,Nat.eqb_refl).
      destruct (@offset_inj (verts D) (demand D h (h x)) x y j k (once d) X Y Q U P). congruence.
    + intros e [x j|x j] V W E R M; [contradiction|].
      exists e. split;auto. split;auto. split;[|auto].
      destruct (label D (head D e)) as [a|a] eqn:L; [|eauto].
      exfalso. destruct (assigned_root W) as [_ [X N]]. apply N.
      assert (J:ci f e=e) by (destruct e; [reflexivity|contradiction]).
      assert (Y:internal D (head D e)) by (split; [now apply head_in|eauto]).
      pose proof (proj2 (transferred_edge _ V E)) as T'.
      rewrite (proj1 (keeps_vertex A Y)) in T'.
      assert (U:h x=head D e) by congruence.
      unfold fixed_edges. rewrite U,L,<-M,J. apply entering_spec. auto.
Qed.
End Assignment.


Definition covers_pins D T f :=
  forall p, valid T p -> exists q, valid D q /\ retained f q /\ ci f q=p.

Lemma retained_inj D T f (d:graph_ok D) (A:arrow D T f) (B:weak D f) p q :
  valid D p -> valid D q -> retained f p -> retained f q ->
  ci f p=ci f q -> p=q.
Proof.
  intros P Q C R E.
  destruct p as [x j|x j],q as [y k|y k].
  - eapply edge17; [exact d|exact A|apply B|exact P|exact Q|exact Logic.I|exact Logic.I|auto].
  - destruct R as [U|U]; [contradiction|]. rewrite <-E,(i_edge A P) in U. contradiction.
  - destruct C as [U|U]; [contradiction|]. rewrite E,(i_edge A Q) in U. contradiction.
  - exact (proj1 (proj2 B) _ _ P Q Logic.I Logic.I E).
Qed.
Definition kept_pin f p :=
  match p, ci f p with
  | Iroot _ _,Iedge _ _ => false
  | _,_ => true
  end.
Lemma kept_pin_iff f p : kept_pin f p=true <-> retained f p.
Proof.
  unfold kept_pin,retained. destruct p as [x j|x j];
  destruct (ci f _) eqn:J; simpl; intuition discriminate.
Qed.
Theorem covers_preserving D T f (d:graph_ok D) (t:graph_ok T)
  (A:arrow D T f) (B:weak D f) (C:covers_pins D T f) : preserving D T f.
Proof.
  intros x X. set (v:=cv f x).
  set (l:=filter (fun p => (cv f (head D p)=?v) && kept_pin f p) (pins D)).
  set (r:=filter (fun p => head T p=?v) (pins T)).
  assert (L:counts (fun p=>valid D p /\ cv f (head D p)=v /\ retained f p) l).
  { split; [apply NoDup_filter,pins_unique;auto|]. intros p. unfold l.
    rewrite filter_In,pins_spec,andb_true_iff,kept_pin_iff,Nat.eqb_eq. tauto. }
  assert (R:counts (fun p=>valid T p /\ head T p=v) r).
  { split; [apply NoDup_filter,pins_unique;auto|]. intros p. unfold r.
    rewrite filter_In,pins_spec,Nat.eqb_eq. tauto. }
  exists l,r. split; [auto|]. split; [auto|].
  rewrite <- (length_map (ci f)). apply Permutation_length,NoDup_Permutation.
  - apply noDup_images; [exact (proj1 L)|].
    intros i j I J E. apply (proj2 L) in I,J.
    eapply retained_inj; [exact d|exact A|exact B| | | | |exact E];tauto.
  - exact (proj1 R).
  - intro p. rewrite in_map_iff,(proj2 R). split.
    + intros (q & <- & Q). apply (proj2 L) in Q. destruct Q as [Y [H _]].
      split; [exact (i_valid A _ Y)|now rewrite (i_commute A _ Y)].
    + intros [P Z]. destruct (C p P) as (q & Q & K & <-).
      exists q. split; auto. apply (proj2 L). now rewrite (i_commute A _ Q) in Z.
Qed.

Lemma assigned_root_surj D T h v j (d:graph_ok D)
    (V:live T v) (J:j<roots T v) (R:roots T v <= total D h v) :
   exists p, valid D p /\ retained (assigned D T h) p /\ ci (assigned D T h) p=Iroot v j.
Proof.
  assert (B:j<weight (verts D) (demand D h v)) by (unfold total in R;lia).
  destruct (@offset_surj (verts D) (demand D h v) j (once d) B) as (x & i & X & I & E).
  unfold demand in I. destruct (h x=?v) eqn:F; [|lia].
  apply Nat.eqb_eq in F. exists (Iroot x i). split; [split;auto|].
  assert (A:ci (assigned D T h) (Iroot x i)=Iroot v j).
  { change (nth (place D h x i) (pool D T (h x)) (Iroot 0 0)=Iroot v j).
    unfold place,pool. rewrite F,E,app_nth1 by (unfold rootrow;rewrite length_map,length_seq;auto).
    unfold rootrow. rewrite nth_indep with (d':=Iroot v 0) by (rewrite length_map,length_seq;auto).
    rewrite map_nth,seq_nth;auto. }
  split;auto. right. rewrite A. exact Logic.I.
Qed.


Lemma wiring_layout D G W (d:graph_ok D) (p:part D G)
    (w:Wiring.valid G W) (c:coherent G W) :
    layout D (output G W) (resolve G W).
Proof.
  constructor.
  - intros x X. exact (Wiring.rho_in x (proj1 w) (proj1 (p x X))).
  - intros x [X [a A]]. destruct (p x X) as (Y & E & F & _).
    assert (T:W x=None).
    { apply (Wiring.internal_stays (Wiring.typed (proj1 w))).
      exists a. rewrite E in A. exact A. }
    split; [now apply Wiring.unchanged|]. split; [exact (eq_sym E)|].
    rewrite F. reflexivity.
  - intros x y a X Y E F. apply Lemma47_coherent; auto.
    apply (part_transfer p p d d).
    exact (sprouts_match d d _ _ X Y E F).
Qed.

Definition lost D G W v :=
  Wiring.vsum (verts D) (fun x =>
    if negb (keep W x) && (resolve G W x =? v) then roots D x else 0).
Definition bound_on_lost G W :=
  forall v, live (output G W) v ->
     match label G v with
     | inl _ => lost G G W v = 0
     | inr _ => lost G G W v <= Wiring.pred G v
     end.
Lemma lost_rootless D G W
   (H:forall x, live D x -> Wiring.dead W x -> roots D x=0) v :
   lost D G W v = 0.
Proof.
  transitivity (Wiring.vsum (verts D) (fun _=>0)); [|apply Wiring.vsum_zero].
  apply Wiring.vsum_ext. intros x X.
  destruct (negb (keep W x) && (resolve G W x =? v)) eqn:E; auto.
  apply andb_true_iff in E. apply H; auto. apply Wiring.keep_iff.
  apply negb_true_iff. exact (proj1 E).
Qed.
Lemma total_wired D G W (d:graph_ok D) v (V:live D v) (K:W v=None) :
    total D (resolve G W) v = roots D v + lost D G W v.
Proof.
  pose proof (vsum_indicator v (fun _=>true) (roots D v) (once d) V) as E.
  cbv beta iota in E.
  unfold total,weight,lost. rewrite <- E at 1. rewrite <- vsum_add.
  apply Wiring.vsum_ext. intros x X. unfold demand. simpl.
  destruct (W x) as [y|] eqn:F.
  - assert (v<>x) by congruence.
    rewrite (proj2 (Nat.eqb_neq _ _) H).
    unfold keep,Wiring.keep. rewrite F. auto.
  - unfold resolve,keep,Wiring.keep. rewrite F,(Wiring.unchanged G W x F).
    rewrite Nat.add_0_r,Nat.eqb_sym. destruct (v =? x) eqn:T; auto.
    apply Nat.eqb_eq in T. congruence.
Qed.
Lemma deg_output ar G W (g:Wiring.Good ar G) (w:Wiring.valid G W) v (K:W v=None) :
   deg (output G W) v = deg G v.
Proof.
  unfold deg,roots,output. pose proof (Wiring.indegree_preserved v g w K). lia.
Qed.
Lemma wiring_budget ar G W (g:Wiring.Good ar G) (w:Wiring.valid G W)
  (b:bound_on_lost G W) : budget G (output G W) (resolve G W).
Proof.
  intros v V. specialize (b _ V). apply Wiring.alive in V. destruct V as [V K].
  rewrite (total_wired G W (wf_from_signature g) _ V K), (deg_output g w v K).
  unfold fixed_edges,deg. destruct (label G v); [rewrite entering_count|simpl]. all:lia.
Qed.

Theorem Lemma51 ar G W (g:Wiring.Good ar G) (w:Wiring.valid G W)
    (c:coherent G W) (b:bound_on_lost G W) :
   exists f, cv f=resolve G W /\ arrow G (output G W) f /\
     weak G f /\ preserving G (output G W) f /\
     (forall x, internal G x -> cv f x=x).
Proof.
  pose proof (wf_from_signature g) as d. pose proof (output_ok d w) as t.
  pose proof (wiring_layout d (self_part G) w c) as A.
  pose proof (wiring_budget g w b) as B.
  pose proof (assigned_arrow d t A B) as F. pose proof (assigned_weak d t A B) as K.
  exists (assigned G (output G W) (resolve G W)).
  split; [reflexivity|]. split; [auto|]. split; [auto|]. split.
  - apply (covers_preserving d t F K). intros [x j|x j] [X J].
    + apply output_live in X. exists (Iedge x j). split.
      * split; [tauto|]. change (j<length (map (resolve G W) (args G x))) in J.
        now rewrite length_map in J.
      * split; [left;exact Logic.I|reflexivity].
    + apply assigned_root_surj; auto.
      apply Wiring.alive in X. destruct X as [X N].
      rewrite (total_wired G W d x X N).
      change (roots G x - charge G W x <= roots G x + lost G G W x). lia.
  - intros x I. exact (proj1 (keeps_vertex A I)).
Qed.


Lemma summand_budget ar D G W (d:graph_ok D) (p:part D G)
  (g:Wiring.Good ar G) (w:Wiring.valid G W)
  (b:forall x, live D x -> Wiring.dead W x -> roots D x=0) :
  budget D (output G W) (resolve G W).
Proof.
  intros v V. apply Wiring.alive in V. destruct V as [Y K].
  rewrite (deg_output g w v K).
  destruct (in_dec Nat.eq_dec v (verts D)) as [X|X].
  - rewrite (total_wired G W d v X K), (@lost_rootless D G W b v),
       <- (proj2 (proj2 (proj2 (p v X)))).
    unfold fixed_edges,deg. destruct (label D v); [rewrite entering_count|simpl];lia.
  - assert (E:total D (resolve G W) v=0).
    { transitivity (Wiring.vsum (verts D) (fun _=>0)); [|apply Wiring.vsum_zero].
      apply Wiring.vsum_ext. intros x A. unfold demand.
      destruct (resolve G W x =? v) eqn:J; auto.
      apply Nat.eqb_eq in J. destruct (W x) as [y|] eqn:L.
      - apply b; auto. exists y. assumption.
      - unfold resolve in J. rewrite (Wiring.unchanged G W x L) in J. congruence. }
    assert (F:fixed_edges D v=[]).
    { destruct (fixed_edges D v) as [|j k] eqn:L; auto.
      assert (P:In j (fixed_edges D v)) by (rewrite L; simpl;auto).
      unfold fixed_edges in P. destruct (label D v); [|contradiction].
      apply entering_spec in P. destruct P as (A & _ & H).
      exfalso. apply X. rewrite <- H. exact (head_in d _ A). }
    rewrite E,F. simpl;lia.
Qed.

Theorem Lemma57_weak ar D G W (d:graph_ok D) (p:part D G)
  (g:Wiring.Good ar G) (w:Wiring.valid G W) (c:coherent G W)
  (b:forall x, live D x -> Wiring.dead W x -> roots D x=0) :
  exists f, cv f=resolve G W /\ arrow D (output G W) f /\
     weak D f /\ (forall x, internal D x -> cv f x=x).
Proof.
  pose proof (wiring_layout d p w c) as F.
  pose proof (summand_budget d p g w b) as B.
  pose proof (output_ok (wf_from_signature g) w) as T.
  exists (assigned D (output G W) (resolve G W)).
  split; [reflexivity|].
  split; [exact (assigned_arrow d T F B)|].
  split; [exact (assigned_weak d T F B)|].
  intros x I. exact (proj1 (keeps_vertex F I)).
Qed.


(* Completing the assignment. A single auxiliary sprout for each possible
   destination supplies all missing argument positions with that destination
   and carries the remaining root occurrences. This also admits isolated
   rootless sprouts, allowed by Definition 22. *)
Definition matching ar D T f :=
   arrow D T f /\ weak D f /\
   exists C J g, Wiring.Good ar C /\ Wiring.Good ar J /\
     (forall x, live D x -> ~ live C x) /\ disjoint_sum D C J /\
     arrow J T g /\ weak J g /\ preserving J T g /\ same D f g.
Lemma upper_nat (l:list nat) : exists k, forall x, In x l -> x<k.
Proof.
  induction l as [|x l [k K]].
  - exists 0. intros y Y. contradiction.
  - exists (S (x+k)). intros y [<-|Y]; [lia|specialize (K _ Y);lia].
Qed.
Lemma vsum_join l r f :
   Wiring.vsum (l++r) f=Wiring.vsum l f+Wiring.vsum r f.
Proof. induction l; simpl; lia. Qed.

Section Completion.
Context {ar:nat->nat} {D G:graph} {W:board}.
Hypotheses (d:graph_ok D) (p:part D G)
  (g:Wiring.Good ar G) (w:Wiring.valid G W) (c:coherent G W)
  (b:forall x, live D x -> Wiring.dead W x -> roots D x=0).
Let T := output G W.
Let h := resolve G W.
Let t : graph_ok T := output_ok (wf_from_signature g) w.
Let A : layout D T h := wiring_layout d p w c.
Let B : budget D T h := summand_budget d p g w b.
Variable k:nat.
Hypotheses (kd:forall x,live D x -> x<k) (kt:forall x,live T x -> x<k)
           (ka:forall x a, live D x -> label D x=inr a -> a<k).

Definition missing := filter (fun x =>
   if in_dec Nat.eq_dec x (verts D) then false
   else match label T x with inl _ => true | _ => false end) (verts T).
Definition aux x := k+x.
Definition deficit x := roots T x-total D h x.
Definition C := Graph (missing ++ map aux (verts T))
  (fun x=> if x <? k then label T x else inr x)
  (fun x=> if x <? k then map aux (args T x) else [])
  (fun x=> if x <? k then 0 else deficit (x-k)).
Definition extend {U:Type} (a e:nat->U) x :=
   if in_dec Nat.eq_dec x (verts D) then a x else e x.
Definition J := Graph (verts D ++ verts C)
  (extend (label D) (label C)) (extend (args D) (args C))
  (extend (roots D) (roots C)).
Definition send := extend h (fun x=>if x <? k then x else x-k).
Lemma old_extend {U:Type} (a e:nat->U) x : live D x -> extend a e x=a x.
Proof. unfold live,extend. destruct in_dec;tauto. Qed.
Lemma missing_iff x : In x missing <-> internal T x /\ ~live D x.
Proof.
  unfold missing,internal,live. rewrite filter_In.
  destruct (in_dec Nat.eq_dec x (verts D)) as [X|X].
  - split;intros H; [destruct H;discriminate|tauto].
  - destruct (label T x) as [a|a].
    + split;intros H;[split;[split;[tauto|eauto]|auto]|tauto].
    + split;intros [H K];[discriminate|destruct H as [_ [u F]];discriminate].
Qed.
Lemma new_cases x : live C x <-> In x missing \/ exists y, live T y /\ x=aux y.
Proof.
  unfold live,C,verts. cbn [Wiring.names].
  rewrite in_app_iff,in_map_iff. split; intros [Q|[y [U Y]]]; [left|right;exists y|left|right;exists y];auto.
Qed.
Lemma aux_high x : (aux x <? k)=false.
Proof. apply Nat.ltb_ge. unfold aux;lia. Qed.
Lemma aux_out x : ~ live D (aux x).
Proof. intro L. apply kd in L. unfold aux in L. lia. Qed.
Lemma miss_low x : In x missing -> (x <? k)=true.
Proof. rewrite missing_iff. intros [[X _] _]. apply Nat.ltb_lt,kt;auto. Qed.
Lemma separate x : live D x -> ~live C x.
Proof.
  intros X Y. apply new_cases in Y. destruct Y as [Y|[y [_ ->]]].
  - apply missing_iff in Y. tauto.
  - exact (aux_out _ X).
Qed.
Lemma new_extend {U:Type} (a e:nat->U) x : live C x -> extend a e x=e x.
Proof. intro X. unfold extend. destruct in_dec; [exfalso;eapply separate;eauto|auto]. Qed.
Lemma all_cases x : live J x <-> live D x \/ live C x.
Proof. apply in_app_iff. Qed.
Lemma old_data x (X:live D x) :
   label J x=label D x /\ args J x=args D x /\ roots J x=roots D x /\ send x=h x.
Proof. repeat split; apply old_extend;exact X. Qed.
Lemma new_data x (X:live C x) :
   label J x=label C x /\ args J x=args C x /\ roots J x=roots C x /\
   send x=(if x <? k then x else x-k).
Proof. repeat split;apply new_extend;exact X. Qed.
Lemma additional x (X:In x missing) :
   label J x=label T x /\ args J x=map aux (args T x) /\ roots J x=0 /\ send x=x.
Proof.
  pose proof (new_data x (proj2 (new_cases x) (or_introl X))) as H.
  unfold C,label,args,roots in H. cbn [Wiring.lbl Wiring.exits Wiring.roots] in H.
  now rewrite (miss_low _ X) in H.
Qed.
Lemma inserted x (X:live T x) :
   label J (aux x)=inr (aux x) /\ args J (aux x)=[] /\
   roots J (aux x)=deficit x /\ send (aux x)=x.
Proof.
  assert (L:live C (aux x)) by (apply new_cases;right;eauto).
  pose proof (new_data _ L) as H.
  unfold C,label,args,roots in H. cbn [Wiring.lbl Wiring.exits Wiring.roots] in H.
  rewrite aux_high in H. replace (aux x-k) with x in H by (unfold aux;lia). auto.
Qed.

Lemma context_ok : Wiring.Good ar C.
Proof.
  constructor.
  - apply NoDup_app.
    + apply NoDup_filter,once,t.
    + pose proof (once t) as P. clear - P.
      induction P; simpl;constructor;auto. intro I. apply in_map_iff in I.
      destruct I as (z & E & Z). unfold aux in E. apply Nat.add_cancel_l in E. congruence.
    + intros x X Y. apply in_map_iff in Y. destruct Y as (y & <- & Y).
      pose proof (miss_low _ X). rewrite aux_high in H. discriminate.
  - intros x X. change (live C x) in X. apply new_cases in X.
    unfold C. cbn [Wiring.exits Wiring.lbl]. destruct X as [X|[y [Y ->]]].
    + rewrite (miss_low _ X),length_map. apply missing_iff in X.
      apply (Wiring.shape (Wiring.well_formed g (proj1 w))). exact (proj1 (proj1 X)).
    + now rewrite aux_high.
  - intros x y X Y. change (live C x) in X. apply new_cases in X.
    unfold C in Y. cbn [Wiring.exits] in Y. destruct X as [X|[z [Z ->]]].
    + rewrite (miss_low _ X) in Y. apply in_map_iff in Y.
      destruct Y as (z & <- & Z). apply new_cases. right. exists z. split;auto.
      apply missing_iff in X. exact (closed_args t x z (proj1 (proj1 X)) Z).
    + rewrite aux_high in Y;contradiction.
Qed.
Lemma union_ok : Wiring.Good ar J.
Proof.
  constructor.
  - apply NoDup_app; [apply (once d)|apply (Wiring.unique context_ok)|apply separate].
  - intros x X. apply all_cases in X. change (length (args J x)=Wiring.degree ar (label J x)).
    destruct X as [X|X].
    + destruct (old_data x X) as [L [E _]]. destruct (p x X) as [U [R [V _]]].
      rewrite L,E,R,V. apply Wiring.shape;auto.
    + destruct (new_data x X) as [L [E _]]. rewrite L,E. apply (Wiring.shape context_ok);auto.
  - intros x y X Y. apply all_cases in X. change (In y (args J x)) in Y. apply all_cases.
    destruct X as [X|X].
    + rewrite (proj1 (proj2 (old_data x X))) in Y. left. exact (closed_args d x y X Y).
    + rewrite (proj1 (proj2 (new_data x X))) in Y. right. exact (Wiring.closed context_ok x y X Y).
Qed.
Lemma union_disjoint : disjoint_sum D C J.
Proof.
  unfold disjoint_sum,transported_sum. rewrite map_id. split;[apply Permutation_refl|].
  split;intros x X;rewrite map_id.
  - destruct (old_data x X) as [L [E [R _]]]. auto.
  - destruct (new_data x X) as [L [E [R _]]]. auto.
Qed.
Lemma ext_sprout x a (X:live J x) (L:label J x=inr a) :
   (live D x /\ label D x=inr a /\ send x=h x /\ a<k) \/
   (a=x /\ k<=x /\ live T (send x)).
Proof.
  apply all_cases in X. destruct X as [X|X].
  - destruct (old_data x X) as [E [_ [_ H]]]. left. rewrite E in L. eauto 6.
  - apply new_cases in X. destruct X as [X|[y [Y ->]]].
    + rewrite (proj1 (additional x X)) in L. apply missing_iff in X.
      destruct X as [[_ [a' A']] _]. congruence.
    + destruct (inserted y Y) as [P [_ [_ Q]]]. right. rewrite Q.
      split; [congruence|]. unfold aux;lia || (split;[lia|auto]).
Qed.
Lemma ext_layout : layout J T send.
Proof.
  constructor.
  - intros x X. apply all_cases in X. destruct X as [X|X].
    + rewrite (proj2 (proj2 (proj2 (old_data x X)))). exact (reaches_vertex A x X).
    + apply new_cases in X. destruct X as [X|[y [Y ->]]].
      * rewrite (proj2 (proj2 (proj2 (additional x X)))). apply missing_iff in X. exact (proj1 (proj1 X)).
      * now rewrite (proj2 (proj2 (proj2 (inserted y Y)))).
  - intros x [X [a F]]. apply all_cases in X. destruct X as [X|X].
    + destruct (old_data x X) as [L [E [_ H]]]. rewrite L in F.
      destruct (keeps_vertex A (conj X (ex_intro _ a F))) as [K [R Q]].
      rewrite L,E,H,K,R,Q. repeat split. apply map_ext_in.
      intros y Y. symmetry. exact (proj2 (proj2 (proj2 (old_data y (closed_args d x y X Y))))).
    + apply new_cases in X. destruct X as [X|[y [Y ->]]].
      * destruct (additional x X) as [L [E [_ H]]]. rewrite L,E,H,map_map. repeat split.
        apply missing_iff in X. rewrite <- (map_id (args T x)) at 1. apply map_ext_in.
        intros y Y. symmetry. exact (proj2 (proj2 (proj2 (inserted y (closed_args t x y (proj1 (proj1 X)) Y))))).
      * rewrite (proj1 (inserted y Y)) in F. discriminate.
  - intros x y a X Y L R.
    destruct (ext_sprout _ X L) as [[U [K [H Z]]]|[E [Z P]]],
             (ext_sprout _ Y R) as [[V [Q [F Z']]]|[E' [Z' P']]]; try lia.
    + rewrite H,F. exact (sends_sprouts A x y U V K Q).
    + replace y with x by congruence. now apply bisim_refl.
Qed.

Lemma total_extension v (V:live T v) :
   total J send v=total D h v + deficit v.
Proof.
  change (Wiring.vsum (verts D ++ (missing++map aux (verts T))) (demand J send v) = total D h v + deficit v).
  rewrite !vsum_join,vsum_map. f_equal.
  - apply Wiring.vsum_ext. intros x X. destruct (old_data x X) as [_ [_ [R E]]].
    unfold demand. now rewrite R,E.
  - assert (Q:Wiring.vsum missing (demand J send v)=0).
    { transitivity (Wiring.vsum missing (fun _=>0)); [|apply Wiring.vsum_zero].
      apply Wiring.vsum_ext. intros x X. unfold demand.
      rewrite (proj1 (proj2 (proj2 (additional x X)))). now destruct (send x =? v). }
    rewrite Q,Nat.add_0_l.
    pose proof (vsum_indicator v (fun _=>true) (deficit v) (once t) V) as U.
    cbv beta iota in U. rewrite <-U at 1.
    apply Wiring.vsum_ext. intros x X. destruct (inserted x X) as [_ [_ [R E]]].
    unfold demand. cbv beta iota. rewrite E,R,Nat.eqb_sym.
    destruct (v=?x) eqn:H;auto. apply Nat.eqb_eq in H. now subst x.
Qed.
Lemma old_pin p' : valid D p' -> valid J p' /\ head J p'=head D p'.
Proof.
  destruct p' as [x j|x j]; intros [X I];destruct (old_data x X) as [_ [E [R H]]].
  - cbn [head valid]. rewrite E,all_cases. auto.
  - cbn [head valid]. rewrite R,all_cases. auto.
Qed.
Lemma only_old e (U:valid J e) (F:is_edge e) (K:head J e < k) :
   valid D e /\ head J e=head D e.
Proof.
  destruct e as [x j|x j]; [|contradiction]. destruct U as [X I].
  apply all_cases in X. destruct X as [X|X].
  - destruct (old_data x X) as [_ [E _]]. cbn [head valid]. rewrite E. now rewrite E in I.
  - apply new_cases in X. destruct X as [X|[y [Y ->]]].
    + destruct (additional x X) as [_ [E _]]. cbn [head] in K.
      rewrite E in I,K. rewrite (nth_indep _ _ (aux 0) I),map_nth in K.
      unfold aux in K. lia.
    + rewrite (proj1 (proj2 (inserted y Y))) in I. inversion I.
Qed.
Lemma fixed_reduced v (V:live T v) : incl (fixed_edges J v) (fixed_edges D v).
Proof.
  intros e H. unfold fixed_edges in H. destruct (label J v) as [a|a] eqn:L; [|contradiction].
  apply entering_spec in H. destruct H as [U [F E]].
  destruct (only_old _ U F (eq_ind_r (fun u=>u<k) (kt _ V) E)) as [Z R].
  assert (X:live D v) by (rewrite <- E,R; exact (head_in d e Z)).
  unfold fixed_edges. rewrite <- (proj1 (old_data v X)),L. apply entering_spec. intuition congruence.
Qed.
Lemma enlarged_budget : budget J T send.
Proof.
  intros v V. rewrite (total_extension v V). unfold deficit.
  assert (P:length (fixed_edges J v)<=length (fixed_edges D v)).
  { apply NoDup_incl_length;[|exact (fixed_reduced _ V)]. unfold fixed_edges.
    destruct (label J v); [apply NoDup_filter,edges_unique;exact (wf_from_signature union_ok)|constructor]. }
  pose proof (B _ V) as Q.
  pose proof (pool_count _ d t (fixed_sub d A v)) as R.
  unfold pool,rootrow in R. rewrite length_app,length_map,length_seq in R. lia.
Qed.
Let a := assigned J T send.
Let j : graph_ok J := wf_from_signature union_ok.
Let F : arrow J T a := assigned_arrow j t ext_layout enlarged_budget.
Let M : weak J a := assigned_weak j t ext_layout enlarged_budget.
Lemma full_pins : covers_pins J T a.
Proof.
  intros [x i|x i] [X I].
  - exists (Iedge x i). split; [|split;[left;exact Logic.I|reflexivity]].
    assert (U:internal T x) by exact (edge_int t (u:=x) (i:=i) (conj X I)).
    destruct (in_dec Nat.eq_dec x (verts D)) as [Z|Z].
    + split;[apply all_cases;auto|]. rewrite (proj1 (proj2 (old_data x Z))).
      change (i<length (map h (args G x))) in I.
      rewrite length_map,<- (proj1 (proj2 (proj2 (p x Z)))) in I. exact I.
    + assert (Y:In x missing) by (apply missing_iff;auto).
      split;[apply all_cases;right;apply new_cases;auto|].
      rewrite (proj1 (proj2 (additional x Y))), length_map;auto.
  - apply assigned_root_surj;auto. rewrite (total_extension x X). unfold deficit;lia.
Qed.

Lemma restriction_arrow : arrow D T a.
Proof.
  constructor.
  - intros x X. apply (v_live F),all_cases;auto.
  - intros x [X [u U]]. destruct (old_data x X) as [L [E _]].
    rewrite <-L,<-E. apply (v_internal F). split;[apply all_cases;auto|]. rewrite L. eauto.
  - intros x i X. apply (i_edge F). exact (proj1 (old_pin _ X)).
  - intros e V. apply (i_valid F). exact (proj1 (old_pin _ V)).
  - intros e V. destruct (old_pin e V) as [Y R]. rewrite <-R. exact (i_commute F e Y).
  - intros x y u X Y U V. apply (v_sprout F x y (a:=u)); try (apply all_cases;auto).
    + now rewrite (proj1 (old_data x X)).
    + now rewrite (proj1 (old_data y Y)).
Qed.
Lemma restriction_weak : weak D a.
Proof.
  assert (I:forall x,internal D x -> internal J x).
  { intros x [X [u U]]. split; [apply all_cases;auto|].
    rewrite (proj1 (old_data x X)). eauto. }
  destruct M as [MI [MR ME]]. split.
  - intros x y X Y. exact (MI _ _ (I _ X) (I _ Y)).
  - split.
    + intros r s R S. exact (MR r s (proj1 (old_pin _ R)) (proj1 (old_pin _ S))).
    + intros e r U V E R H. destruct (old_pin _ U) as [Y Z].
      destruct (ME e r Y (proj1 (old_pin _ V)) E R H) as (q & Q & P & [u L] & K).
      assert (N:e=q) by (apply (edge17 j F MI _ _ Y Q E P); congruence).
      subst q. exists e. split;auto. split;auto. split;auto.
      exists u. rewrite Z,(proj1 (old_data _ (head_in d e U))) in L. auto.
Qed.
Lemma complete_assignment :
   exists f, (forall x, live D x -> cv f x=h x) /\ matching ar D T f /\
     (forall x, internal D x -> cv f x=x).
Proof.
  exists a. split.
  - intros x X. exact (proj2 (proj2 (proj2 (old_data x X)))).
  - split.
    + split; [exact restriction_arrow|]. split; [exact restriction_weak|].
      exists C,J,a. split; [apply context_ok|]. split; [apply union_ok|].
      split; [apply separate|]. split; [apply union_disjoint|].
      split; [exact F|]. split; [exact M|]. split.
      * exact (covers_preserving j t F M full_pins).
      * split;auto.
    + intros x [X U]. change (send x=x).
      rewrite (proj2 (proj2 (proj2 (old_data x X)))). exact (proj1 (keeps_vertex A (conj X U))).
Qed.
End Completion.

Theorem Lemma57 ar D G W (d:graph_ok D) (p:part D G)
  (g:Wiring.Good ar G) (w:Wiring.valid G W) (c:coherent G W)
  (b:forall x, live D x -> Wiring.dead W x -> roots D x=0) :
  exists f, (forall x, live D x -> cv f x=resolve G W x) /\
    matching ar D (output G W) f /\ (forall x, internal D x -> cv f x=x).
Proof.
  set (tag:=fun x=>match label D x with inr a=>a | _=>0 end).
  destruct (upper_nat (verts D ++ verts (output G W) ++ map tag (verts D))) as [k K].
  apply (complete_assignment d p g w c b (k:=k)).
  - intros x X. apply K,in_or_app. left;auto.
  - intros x X. apply K,in_or_app. right. apply in_or_app. left;auto.
  - intros x u X L. apply K,in_or_app. right. apply in_or_app. right.
    apply in_map_iff. exists x. split;auto. unfold tag. rewrite L. reflexivity.
Qed.

Lemma preserving_match ar D T f (d:Wiring.Good ar D) (A:arrow D T f)
     (B:weak D f) (P:preserving D T f) : matching ar D T f.
Proof.
  split;auto. split;auto. exists empty,D,f. split.
  - constructor; [constructor|intros x X;contradiction|intros x y X;contradiction].
  - split;auto. split; [intros x X Y;contradiction|]. split.
    + split; [rewrite map_id; simpl;rewrite app_nil_r;apply Permutation_refl|].
      split; intros x X; [rewrite map_id;auto|contradiction].
    + split;auto. split;auto. split;auto. split;auto.
Qed.
Theorem Lemma51_matching ar G W (g:Wiring.Good ar G) (w:Wiring.valid G W)
    (c:coherent G W) (b:bound_on_lost G W) :
   exists f, cv f=resolve G W /\ matching ar G (output G W) f /\
     preserving G (output G W) f /\ (forall x, internal G x -> cv f x=x).
Proof.
  destruct (Lemma51 g w c b) as (f & E & A & B & P & X).
  exists f. split;auto. split;auto. now apply preserving_match.
Qed.
Lemma rootless_bound G W
    (H:forall x, live G x -> Wiring.dead W x -> roots G x=0) : bound_on_lost G W.
Proof.
  intros x X. rewrite (@lost_rootless G G W H x). destruct (label G x);auto;lia.
Qed.

Definition blank : board := fun _=>None.
Lemma blank_cost G x : charge G blank x=0.
Proof.
  unfold charge,Wiring.load. induction (Wiring.heads G);simpl;auto.
Qed.
Lemma blank_valid G : Wiring.valid G blank.
Proof.
  split.
  - split.
    + intros x y E. discriminate.
    + intros x R. destruct (Wiring.split_reach R) as (z & E & _). discriminate.
  - intro x. change (charge G blank x<=roots G x). rewrite blank_cost;lia.
Qed.
Lemma blank_args G x : args (output G blank) x=args G x.
Proof. change (map (fun x:nat=>x) (args G x)=args G x). apply map_id. Qed.
Lemma blank_valid_pin G p : valid (output G blank) p <-> valid G p.
Proof.
  destruct p as [x i|x i];cbn [valid];rewrite output_live.
  - rewrite blank_args.
    unfold keep,Wiring.keep,blank. tauto.
  - change ((live G x /\ true=true) /\ i < roots G x-charge G blank x <-> live G x /\ i < roots G x).
    rewrite blank_cost,Nat.sub_0_r. tauto.
Qed.
Lemma blank_head G p : head (output G blank) p=head G p.
Proof. destruct p;cbn [head];[rewrite blank_args|];auto. Qed.
Lemma forget_blank G D f (g:graph_ok G) (F:arrow D (output G blank) f) :
   arrow D G f.
Proof.
   constructor.
   - intros x X. exact (proj1 (proj1 (output_live G blank _) (v_live F x X))).
   - intros x X. destruct (v_internal F X) as [L E]. rewrite blank_args in E. split;auto.
   - exact (i_edge F).
   - intros p P. apply blank_valid_pin. exact (i_valid F _ P).
   - intros p P. rewrite <-blank_head. exact (i_commute F _ P).
   - intros x y u X Y U V. destruct (v_sprout F x y X Y U V) as [R [H Rxy]].
     exists R. split;[|auto]. intros z s E.
     specialize (H _ _ E). rewrite !output_live,!blank_args in H. tauto.
Qed.
Theorem Lemma57_sum ar D G (d:graph_ok D) (p:part D G) (g:Wiring.Good ar G) :
  exists f, (forall x,live D x -> cv f x=x) /\ matching ar D G f.
Proof.
  assert (c:coherent G blank) by (split;[intros x y _ _ _;auto|intros x y _ _ _ I;discriminate]).
  assert (b:forall x,live D x -> Wiring.dead blank x -> roots D x=0)
     by (intros x X [y E];discriminate).
  destruct (Lemma57 d p g (blank_valid G) c b) as (f & I & [F [M K]] & _).
  exists f. split;[exact I|]. pose proof (wf_from_signature g) as gg.
  split; [exact (forget_blank gg F)|]. split;auto.
  destruct K as (C & J & a & U & V & Z & Q & R & H & P & L).
  exists C,J,a. split;auto. split;auto. split;auto. split;auto.
  split; [exact (forget_blank gg R)|]. split;auto. split;auto.
  intros x X. destruct (P x X) as [l [r [A [[N Y] E]]]].
  exists l,r. split;auto. split;auto. split;auto. intro i.
  rewrite (Y i),blank_valid_pin,blank_head. tauto.
Qed.
