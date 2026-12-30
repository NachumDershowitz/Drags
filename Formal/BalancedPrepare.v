(* Choose a single context for a whole finite path. An active context
   sprout is given its own fresh variable. The change is invisible in
   the product because every such vertex is removed by the wiring. *)
From Coq Require Import List Arith Bool Lia Permutation.
Require Import Wiring Sharing Sums Indexed Interface Product ContextStage FiniteStages
 Monotonicity BoundNames OperationTransport Step87 BalancedBoard.
Require Fresh.
Set Implicit Arguments.

Definition paint n K (W:board) G :=
 Graph (verts G) (fun x=>if in_dec Nat.eq_dec x (verts K)
    then match W x with None=>label G x|Some _=>inr (n+x) end
    else label G x) (args G) (roots G).
Lemma paint_keep n K W G x (T:W x=None) : label (paint n K W G) x=label G x.
Proof.
 cbn [label paint lbl]. destruct in_dec;[rewrite T|];auto.
Qed.
Lemma paint_input n K W G x (X:~ live K x) : label (paint n K W G) x=label G x.
Proof. cbn [label paint lbl]. destruct in_dec;[contradiction|auto]. Qed.
Lemma paint_ctx n K W G x (X:live K x) :
 label (paint n K W G) x=match W x with None=>label G x|Some _=>inr (n+x) end.
Proof. cbn [label paint lbl]. destruct in_dec;[auto|contradiction]. Qed.
Lemma paint_output n K W G : same_data (output G W) (output (paint n K W G) W).
Proof.
 split;[reflexivity|intros x X]. apply wire_live in X. split;[|split;reflexivity].
 exact (eq_sym (@paint_keep n K W G x (proj2 X))).
Qed.

Section Refresh.
Context {D K G:graph} {W:board} {n:nat}.
Variable A:board_ok D K G W.
Variable U:same_targets D W.
Variable C:graph_ok K.
Variable B:forall a,In a (var_names G) -> a<n.
Let S:=proj1 A.
Let g:=proj1 (proj2 A).
Let t:=typed (proj1 (proj1 (proj2 (proj2 A)))).
Let G':=paint n K W G.
Let K':=paint n K W K.
Lemma paint_ok H (O:graph_ok H) (L:intact H G) : graph_ok (paint n K W H).
Proof.
 constructor;[exact (once O)|exact (closed_args O)|].
 intros x a X Y. destruct (W x) eqn:E.
 - destruct (t E) as [_ [[b T] _]]. change (label G x=inr b) in T.
   rewrite <- (proj1 (proj2 (L _ X))) in T. exact (leaf O _ X T).
 - rewrite (@paint_keep _ _ _ _ _ E) in Y. exact (leaf O _ X Y).
Qed.
Lemma context_ok : graph_ok K'.
Proof. exact (paint_ok C (whole_right S)). Qed.
Lemma sum_ok : graph_ok G'.
Proof. apply (paint_ok g);unfold intact;auto. Qed.
Lemma painted_sum : beside D K' G'.
Proof.
 split;[apply S|split];intros x X.
 - destruct (proj1 (proj2 S) _ X) as [L R]. split;[|exact R].
   unfold G';rewrite (@paint_input _ _ _ _ _ (separate S g _ X));auto.
 - destruct (proj2 (proj2 S) _ X) as [L R]. split;[|exact R].
   unfold K',G'. rewrite !paint_ctx;[destruct (W x);congruence|exact X|exact X].
Qed.
Lemma painted_valid : valid G' W.
Proof.
 destruct (proj1 (proj2 (proj2 A))) as [[R F] Q]. split;[split;[|auto]|exact Q].
 intros x y T. destruct (R x y T) as [X [[a M] Y]]. split;auto. split;[|exact Y].
 destruct (in_dec Nat.eq_dec x (verts K)) as [L|L].
 - exists (n+x);change (label (paint n K W G) x=inr (n+x)). rewrite paint_ctx,T;auto.
 - exists a;change (label (paint n K W G) x=inr a). rewrite paint_input;auto.
Qed.
Lemma unique_mark x y (X:live K x) (Y:live G y) (Z:dead W x)
 (L:label G' x=label G' y) : x=y.
Proof.
 destruct Z as [v H]. unfold G' in L. rewrite (@paint_ctx _ _ _ _ _ X),H in L.
 assert (T:label G y<>inr (n+x)).
 { intros J. assert (R:In (n+x) (var_names G)) by (apply has_name;exists y;auto).
   specialize (B _ R);lia. }
 destruct (in_dec Nat.eq_dec y (verts K)) as [M|M].
 - rewrite (@paint_ctx _ _ _ _ _ M) in L;destruct (W y);[injection L;lia|congruence].
 - rewrite paint_input in L;auto;congruence.
Qed.
Lemma painted_clean : clean_board D K' W.
Proof.
 split;intros x y X Y Z L.
 - apply (@unique_mark x y X (proj1 (whole_right S _ Y)) Z).
   now rewrite (proj2 (part_right painted_sum _ X)),(proj2 (part_right painted_sum _ Y)).
 - apply (separate S g y Y). rewrite <- (@unique_mark x y X (proj1 (whole_left S _ Y)) Z);[auto|].
   now rewrite (proj2 (part_right painted_sum _ X)),(proj2 (part_left painted_sum _ Y)).
Qed.
Lemma passive_mark x y (X:live G x) (Y:live G y) (T:W x=None)
 (L:label G' x=label G' y) : W y=None.
Proof.
 destruct (W y) eqn:Q;auto. exfalso. destruct (part_cases S _ Y) as [Z|Z].
 - unfold G' in L. rewrite (@paint_keep _ _ _ _ _ T),paint_input in L;[|exact (separate S g _ Z)].
   pose proof (proj1 (proj1 (proj2 (proj2 (proj2 A)))) x y X Y L) as R.
   unfold keep,Wiring.keep in R;rewrite T,Q in R;discriminate.
 - pose proof (@unique_mark _ _ Z X (ex_intro _ n0 Q) (eq_sym L));congruence.
Qed.
Lemma painted_uniform : uniform_on G' W.
Proof.
 intros x y X Y L. destruct (W x) eqn:P,(W y) eqn:Q;auto.
 - destruct (part_cases S _ X) as [M|M],(part_cases S _ Y) as [N|N].
   + f_equal. apply (@U x y _ _ M N);auto.
     now rewrite <- (proj2 (part_left painted_sum _ M)), <- (proj2 (part_left painted_sum _ N)).
   + pose proof (@unique_mark _ _ N X (ex_intro _ n1 Q) (eq_sym L));congruence.
   + pose proof (@unique_mark _ _ M Y (ex_intro _ n0 P) L);congruence.
   + pose proof (@unique_mark _ _ M Y (ex_intro _ n0 P) L);congruence.
 - pose proof (@passive_mark _ _ Y X Q (eq_sym L));congruence.
 - pose proof (@passive_mark _ _ X Y P L);congruence.
Qed.
Lemma painted_board : board_ok D K' G' W.
Proof.
 split;[exact painted_sum|]. split;[exact sum_ok|]. split;[exact painted_valid|].
 split;[exact (fixed_targets sum_ok painted_valid painted_uniform)|].
 exact (proj2 (proj2 (proj2 (proj2 A)))).
Qed.
End Refresh.

Definition prepared (D K K':graph) (W W':board) :=
 exists J k n,equimorphism K J k /\ K'=paint n J W' J /\
  (forall x,live D x -> W' x=option_map k (W x)) /\
  (forall x,live K x -> W' (k x)=W x).
Lemma prepare_board (D X:named) K G W (l:list nat)
 (C:graph_ok K) (A:board_ok D K G W) (U:same_targets D W) (Y:graph_of X=output G W) :
 exists P K' G' W', prepared D K K' W W' /\ graph_ok K' /\ board_ok D K' G' W' /\
   same_targets D W' /\ clean_board D K' W' /\ (forall x,In x l -> ~live K' x) /\
   graph_of P=output G' W' /\ renaming X P.
Proof.
 destruct (fresh_copy C (verts D++l)) as [J [k [O [M N]]]].
 assert (I:along D D (fun x=>x)).
 { split;[split;[rewrite map_id;auto|intros;rewrite map_id;auto]|auto]. }
 assert (R:forall x,live D x -> ~live J x) by (intros;apply N,in_or_app;auto).
 destruct (move_board I M C O A R) as [H [V [g F]]].
 pose proof (new_valid F) as B.
 assert (U':same_targets D V).
 { intros x y u v X0 Y0 E0 U0 V0.
   pose proof (binding F _ X0) as T. pose proof (binding F _ Y0) as T'.
   simpl in T,T'. rewrite T in U0. rewrite T' in V0.
   destruct (W x) eqn:X1,(W y) eqn:Y1;try discriminate.
   pose proof (U _ _ _ _ X0 Y0 E0 X1 Y1);simpl in U0,V0;congruence. }
 destruct (Fresh.high (var_names H)) as [n L].
 pose proof (@painted_board D J H V n B U' L) as H0.
 pose proof (@painted_clean D J H V n B L) as K0.
 pose proof (equiv_data (new_output F) (paint_output n J V H)
    (board_output_ok B) (board_output_ok H0)) as T.
 rewrite <- Y in T.
 destruct (transport_names X (board_output_ok H0) T) as [P [P0 I0]].
 exists P,(paint n J V J),(paint n J V H),V.
 split.
 - exists J,k,n. split;auto. split;auto. split;[exact (binding F)|].
   intros x Z. rewrite (attachment F _ Z);destruct (W x);auto.
 - split;[exact (@context_ok D J H V n B O)|]. split;auto. split;auto. split;auto.
   split;[intros x Z;apply N,in_or_app;auto|]. split;[exact P0|exists g;exact I0].
Qed.
