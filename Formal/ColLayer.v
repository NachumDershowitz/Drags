(* Simultaneous backward viability for all possible starting classes.
   Store adjacency lists once. Each round scans the rows, testing each
   head against the preceding list of viable vertices. No walk or
   repeated occurrence of a viable start is stored. *)
Require Import ColBase ColValues.
Import ListNotations.
Set Implicit Arguments.

Definition adjacency (G:graph) := map (fun x=>(x,args G x)) (verts G).
Definition is_marked (xs:list nat) (x:nat) :=
 if in_dec Nat.eq_dec x xs then true else false.
Lemma is_marked_spec xs x : is_marked xs x=true <-> In x xs.
Proof. unfold is_marked. destruct (in_dec _ _ _);intuition discriminate. Qed.

Definition previous (rows:list (nat*list nat)) (xs:list nat) :=
 map fst (filter (fun r=>existsb (is_marked xs) (snd r)) rows).

Fixpoint viable (rows:list (nat*list nat)) (n:nat) :=
 match n with
 | 0=>map fst rows
 | S k=>previous rows (viable rows k)
 end.

Lemma previous_spec G xs u :
 In u (previous (adjacency G) xs) <->
 live G u /\ exists v,In v (args G u) /\ In v xs.
Proof.
 unfold previous,adjacency. rewrite in_map_iff;split.
 - intros [r [<- T]]. apply filter_In in T as [I H].
   apply in_map_iff in I as [y [<- Y]]. split;[exact Y|].
   apply existsb_exists in H as [v [Z W]]. exists v. split;[exact Z|].
   apply is_marked_spec,W.
 - intros [U [v [V W]]]. exists (u,args G u). split;[reflexivity|].
   apply filter_In;split.
   + apply in_map_iff;exists u;auto.
   + apply existsb_exists;exists v;split;[exact V|apply is_marked_spec,W].
Qed.

Lemma remove_first G (g:graph_ok G) u n z (W:walk G u n z) :
 live G u /\
 forall k,n=S k -> exists v,In v (args G u) /\ walk G v k z.
Proof.
 induction W as [U|i x y T [U F] Y].
 - split;auto;intros;discriminate.
 - split;auto. intros k N. injection N as N;subst k.
   destruct i as [|i].
   + pose proof (walk_zero T eq_refl) as E;subst x.
     exists y;split;auto. constructor. exact (closed_args g u y U Y).
   + destruct (F i eq_refl) as [v [V R]]. exists v;split;auto.
     exact (@along G v i x y R Y).
Qed.

Theorem viable_spec G (g:graph_ok G) n u :
 In u (viable (adjacency G) n) <-> exists z,walk G u n z.
Proof.
 revert u. induction n as [|n IH];intros u;cbn [viable].
 - unfold adjacency;rewrite map_map.
   change (In u (map (fun x:nat=>x) (verts G)) <-> exists z,walk G u 0 z).
   rewrite map_id. split;[intros U;exists u;now constructor|].
   intros [z W]. exact (proj1 (remove_first g W)).
 - rewrite previous_spec. split.
   + intros [U [v [V T]]]. apply IH in T as [z W].
     exists z. exact (splicing (@along G u 0 u v (@stay G u U) V) W).
   + intros [z W]. destruct (remove_first g W) as [U F].
     destruct (F n eq_refl) as [v [V T]]. split;auto.
     exists v;split;auto. apply IH;exists z;auto.
Qed.

Lemma viable_size G n :
 length (viable (adjacency G) n) <= length (verts G).
Proof.
 destruct n as [|n];cbn [viable].
 - unfold adjacency;now rewrite !length_map.
 - unfold previous;rewrite length_map.
   transitivity (length (adjacency G));[|unfold adjacency;now rewrite length_map].
   generalize (adjacency G) as rows. intros rows.
   set (b:=fun r:nat*list nat=>existsb (is_marked (viable rows n)) (snd r)).
   pose proof (filter_length b rows). lia.
Qed.

Definition sprout_start Q (c:nat->nat) xs x :=
 match label Q x with
 | inr _=>is_marked xs (c x)
 | inl _=>false
 end.
Definition test_rows Q c rows n :=
 let xs:=viable rows n in existsb (sprout_start Q c xs) (verts Q).
Definition layer_fast Q c n := test_rows Q c (adjacency (Tgraph Q c)) n.

Theorem fast_spec ar Q E c (O:object ar Q) (C:classes ar Q E c) n :
 layer_fast Q c n=true <->
 exists x a y,live Q x /\ label Q x=inr a /\ walk (Tgraph Q c) (c x) n y.
Proof.
 unfold layer_fast,test_rows. rewrite existsb_exists. split.
 - intros [x [X H]]. unfold sprout_start in H.
   destruct (label Q x) as [a|a] eqn:L;[discriminate|].
   apply is_marked_spec in H.
   apply (viable_spec (Tgraph_ok O C)) in H as [y W].
   exists x,a,y;auto.
 - intros [x [a [y [X [L W]]]]]. exists x;split;auto.
   unfold sprout_start;rewrite L. apply is_marked_spec,(viable_spec (Tgraph_ok O C)).
   exists y;auto.
Qed.

Theorem layer_exact ar Q E c (O:object ar Q) (C:classes ar Q E c) n :
 layer_fast Q c n=layer_test Q c n.
Proof.
 assert (L:layer_fast Q c n=true <-> layer_test Q c n=true).
 { rewrite (fast_spec O C n),(layer_spec C n);tauto. }
 destruct (layer_fast Q c n),(layer_test Q c n);intuition discriminate.
Qed.

(* It suffices to take as many rounds as there are classes. *)
Definition cycle_test Q c :=
 let rows:=adjacency (Tgraph Q c) in test_rows Q c rows (length rows).

Theorem cycle_test_exact ar Q E c (O:object ar Q) (C:classes ar Q E c) :
 cycle_test Q c=layer_test Q c (length (verts Q)).
Proof.
 change (layer_fast Q c (length (adjacency (Tgraph Q c)))=layer_test Q c (length (verts Q))).
 rewrite (layer_exact O C). unfold adjacency. rewrite length_map.
 assert (L:layer_test Q c (length (verts (Tgraph Q c)))=true <->
           layer_test Q c (length (verts Q))=true).
 { rewrite (detected O C (Nat.le_refl _)),(detected O C (Tgraph_size Q c));tauto. }
 destruct (layer_test Q c (length (verts (Tgraph Q c)))),
          (layer_test Q c (length (verts Q)));intuition discriminate.
Qed.

Definition cutoff_fast ar Q E c (O:object ar Q) (C:classes ar Q E c) :
 {danger Q c}+{stop Q c (length (verts Q))}.
Proof.
 destruct (cycle_test Q c) eqn:T;rewrite (cycle_test_exact O C) in T.
 - left;exact (proj1 (detected O C (Tgraph_size Q c)) T).
 - right;exact (proj1 (not_detected C _) T).
Defined.
