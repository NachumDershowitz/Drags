(* A constructive solver for the value equations, followed by a finite
   test for a reachable cycle in the resulting graph of classes. *)
Require Import ColBase ColValuesClosure.
Import ListNotations.
Set Implicit Arguments.

Lemma chosen_classes ar Q E (O:object ar Q) (e:equations Q E)
 (T:consistent Q (closed_pairs Q E)=true) :
 classes ar Q E (choose Q (closed_pairs Q E)).
Proof.
 pose proof (@finite_closure Q E (proj1 O) e) as C.
 constructor.
 - intros x X. exact (proj1 (choose_class C x X)).
 - intros x X. exact (proj2 (choose_class C x X)).
 - intros x y P. exact (choose_constant C _ _ (equations_in C _ P)).
 - intros x X. exact (internal_choice O C T X).
 - intros H m h M A x X.
   exact (@forced_pairs Q H E m (proj1 O) (proj1 h) e M A x _ (choose_related C x X)).
Qed.
Lemma clash ar Q E (O:object ar Q) (e:equations Q E)
 (T:consistent Q (closed_pairs Q E)=false) :
 ~exists H m,object ar H /\ arrow Q H m /\ respects E H m.
Proof.
 intros (H&m&h&M&A).
 pose proof (@consistency_required Q H E m (proj1 O) (proj1 h) e M A).
 congruence.
Qed.

Definition solve_values ar Q E (O:object ar Q) (e:equations Q E) :
 {c:nat->nat | classes ar Q E c} + {~exists H m,object ar H /\ arrow Q H m /\ respects E H m}.
Proof.
 destruct (consistent Q (closed_pairs Q E)) eqn:T.
 - left;exists (choose Q (closed_pairs Q E)). exact (chosen_classes O e T).
 - right;exact (clash O e T).
Defined.


Lemma class_vertex ar Q E c (C:classes ar Q E c) x :
 live (Tgraph Q c) x <-> live Q x /\ c x=x.
Proof.
 change (In x (nodup Nat.eq_dec (map c (verts Q))) <-> live Q x /\ c x=x).
 rewrite nodup_In,in_map_iff. split.
 - intros (y&<-&Y). split;[exact (c_live C y Y)|exact (c_id C y Y)].
 - intros [X D]. exists x;auto.
Qed.
Lemma Tgraph_ok ar Q E c (O:object ar Q) (C:classes ar Q E c) : graph_ok (Tgraph Q c).
Proof.
 constructor.
 - apply NoDup_nodup.
 - intros x y X Y. destruct (proj1 (class_vertex C x) X) as [U _].
   apply in_map_iff in Y as (z&<-&Z).
   pose proof (closed_args (proj1 O) x z U Z) as K.
   apply (class_vertex C);exact (conj (c_live C z K) (c_id C z K)).
 - intros x a X Y. destruct (proj1 (class_vertex C x) X) as [U _].
   change (map c (args Q x)=[]).
   rewrite (@leaf Q (proj1 O) x a U Y);reflexivity.
Qed.
Lemma Tgraph_size Q c : length (verts (Tgraph Q c))<=length (verts Q).
Proof.
 rewrite <- (length_map c (verts Q)) at 1.
 apply NoDup_incl_length;[apply NoDup_nodup|].
 intros x X;apply nodup_In in X;exact X.
Qed.


(* Until the first repetition, remember for each visited vertex both
   a prefix reaching it and a suffix leading to the current endpoint. *)
Lemma visited G x n y (g:graph_ok G) (W:walk G x n y) :
 class_cycle G x \/
 exists vs, NoDup vs /\ incl vs (verts G) /\ length vs=S n /\
   forall z,In z vs -> exists d k, walk G x d z /\ walk G z k y.
Proof.
 induction W as [X|n u v W IH V].
 - right;exists [x]. split;[constructor;[intros []|constructor]|].
   split;[intros z [<-|[]];exact X|]. split;[auto|].
   intros z [<-|[]]. exists 0,0;split;constructor;auto.
 - destruct IH as [C|(vs&D&I&N&A)];[now left|].
   destruct (in_dec Nat.eq_dec v vs) as [Z|Z].
   + left. destruct (A v Z) as [d [k [B R]]]. exists v,d,k.
     split;[exact B|]. eapply along;[exact R|exact V].
   + pose proof (@along G x n u v W V) as Y.
     pose proof (walk_live g Y) as T.
     right;exists (v::vs). split;[constructor;auto|].
     split;[intros z [<-|J];[exact T|exact (I _ J)]|].
     split;[cbn;now rewrite N|]. intros z [<-|J].
     * exists (S n),0;split;[exact Y|constructor;exact T].
     * destruct (A z J) as (d&k&B&R). exists d,(S k);split;[exact B|].
       eapply along;[exact R|exact V].
Qed.

Theorem long_walk_cycle G x n y (g:graph_ok G) (W:walk G x n y)
 (N:length (verts G)<=n) : class_cycle G x.
Proof.
 destruct (visited g W) as [C|(vs&D&I&K&A)];auto.
 pose proof (NoDup_incl_length D I);lia.
Qed.

(* Deduplication at every layer keeps the working set at most the size
   of the class graph even when there are exponentially many walks. *)
Fixpoint ends (G:graph) (x n:nat) : list nat :=
 match n with
 | 0=>[x]
 | S k=>nodup Nat.eq_dec (flat_map (args G) (ends G x k))
 end.
Lemma ends_spec G x n (X:live G x) y : In y (ends G x n) <-> walk G x n y.
Proof.
 revert y. induction n;intro y;cbn [ends].
 - split;[intros [<-|[]];constructor;auto|inversion 1;now left].
 - rewrite nodup_In,in_flat_map. split.
   + intros [z [T U]]. eapply along;[apply IHn;exact T|exact U].
   + inversion 1;subst. eexists;split;[apply IHn;eassumption|eassumption].
Qed.


Definition reaches_layer Q c n x :=
 match label Q x with
 | inl _=>false
 | inr _=>match ends (Tgraph Q c) (c x) n with []=>false | _::_=>true end
 end.
Definition layer_test Q c n := existsb (reaches_layer Q c n) (verts Q).
Lemma layer_spec ar Q E c (C:classes ar Q E c) n :
 layer_test Q c n=true <->
 exists x a y,live Q x /\ label Q x=inr a /\ walk (Tgraph Q c) (c x) n y.
Proof.
 unfold layer_test. rewrite existsb_exists. split.
 - intros [x [X T]]. unfold reaches_layer in T.
   destruct (label Q x) as [a|a] eqn:L;[discriminate|].
   destruct (ends (Tgraph Q c) (c x) n) as [|y l] eqn:D;[discriminate|].
   exists x,a,y;split;[exact X|]. split;[exact L|].
   assert (M:live (Tgraph Q c) (c x)).
   { apply (class_vertex C);exact (conj (c_live C x X) (c_id C x X)). }
   apply (@ends_spec _ _ n M y);rewrite D;now left.
 - intros (x&a&y&X&L&W). exists x;split;[exact X|].
   unfold reaches_layer;rewrite L.
   assert (M:live (Tgraph Q c) (c x)).
   { apply (class_vertex C);exact (conj (c_live C x X) (c_id C x X)). }
   apply (@ends_spec _ _ n M y) in W. destruct (ends (Tgraph Q c) (c x) n);[contradiction|auto].
Qed.
Lemma detected ar Q E c (O:object ar Q) (C:classes ar Q E c) n
 (B:length (verts (Tgraph Q c))<=n) :
 layer_test Q c n=true <-> danger Q c.
Proof.
 rewrite (layer_spec C n). split.
 - intros (x&a&y&X&L&W). exists x,a;split;[exact X|]. split;[exact L|].
   exact (long_walk_cycle (Tgraph_ok O C) W B).
 - intros (x&a&X&L&Z). destruct (every_length Z n) as [y W].
   exists x,a,y;auto.
Qed.
Lemma not_detected ar Q E c (C:classes ar Q E c) n :
 layer_test Q c n=false <-> stop Q c n.
Proof.
 split.
 - intros T x a X L y W.
   assert (K:layer_test Q c n=true) by (apply (layer_spec C n);exists x,a,y;auto).
   congruence.
 - intro S. destruct (layer_test Q c n) eqn:T;auto.
   apply (layer_spec C n) in T as (x&a&y&X&L&W). contradiction (S x a X L y W).
Qed.

Definition cutoff ar Q E c (O:object ar Q) (C:classes ar Q E c) :
 {danger Q c}+{stop Q c (length (verts Q))}.
Proof.
 destruct (layer_test Q c (length (verts Q))) eqn:T.
 - left;exact (proj1 (detected O C (Tgraph_size Q c)) T).
 - right;exact (proj1 (not_detected C _) T).
Defined.

