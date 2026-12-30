(* Lemma 87 with arbitrary names. Input graphs may be equimorphic to
   the products of the inner witness. The outer product may have no
   residual root-map. The inherited relation is preserved pointwise,
   so any restriction giving a residual map is preserved as well. *)
From Coq Require Import List Arith Lia Permutation.
Require Import Wiring Sharing Sums Product Indexed Interface Monotonicity BoundNames
 Pair87 OperationTransport.
Require Fresh Transport RootMaps.
Set Implicit Arguments.

Lemma fresh_copy (K:graph) (O:graph_ok K) (l:list nat) :
 exists K' k,graph_ok K' /\ equimorphism K K' k /\ forall x,In x l -> ~ live K' x.
Proof.
 destruct (Fresh.high l) as [n N]. exists (Fresh.shift n K),(Nat.add n).
 split;[apply Fresh.shift_ok;auto|split;[apply Fresh.shift_map|]].
 intros x X Y. apply in_map_iff in Y as [u [<- U]]. specialize (N _ X);lia.
Qed.
Lemma equiv_data D E F i (A:equimorphism D E i) (B:same_data E F)
 (e:graph_ok E) (f:graph_ok F) : equimorphism D F i.
Proof.
 split.
 - eapply Permutation_trans;[exact (proj1 A)|].
   apply NoDup_Permutation;[apply (once e)|apply (once f)|apply B].
 - intros x X. destruct (proj2 A x X) as [P [Q R]],
     (proj2 B _ (Transport.image A _ X)) as [T [U V]].
   split;[congruence|split;congruence].
Qed.
Lemma relab_uniform L R B B' f (I:forall a b,f a=f b->a=b)
 (Q:uniform_pair L R B B') : uniform_pair (relab f L) (relab f R) B B'.
Proof.
 destruct Q as [A [D T]]. split;[|split];intros x y u v X Y H Z Z'.
 - exact (A x y u v X Y (letter_inv f I _ _ H) Z Z').
 - exact (D x y u v X Y (letter_inv f I _ _ H) Z Z').
 - exact (T x y u v X Y (letter_inv f I _ _ H) Z Z').
Qed.
Lemma board_output_ok D K G W (A:board_ok D K G W) : graph_ok (output G W).
Proof. exact (output_ok (proj1 (proj2 A)) (proj1 (proj2 (proj2 A)))). Qed.

Section Monotone.
Context {L R P Q D E:named} {C G G' K J J':graph}
 {B B' W V:board} {eta mu d e:nat->nat}.
Variable inner : extension L R P Q C G G' B B' eta.
Variable input_left : along D P d.
Variable input_right : along E Q e.
Variable outer : operation D E K J J' W V mu.
Variable mode : outer_case D E C K B W V d e.

Theorem step87 :
 exists f F S T U U' g h,
   (forall a b,f a=f b -> a=b) /\
   operation (relnamed f L) (relnamed f R) F S T U U' eta /\
   equimorphism (output J W) (output S U) g /\
   equimorphism (output J' V) (output T U') h /\
   (uniform_pair L R B B' -> uniform_pair D E W V ->
       uniform_pair (relnamed f L) (relnamed f R) U U') /\
   (forall x y,live (output J W) x ->
       (mates D E x y \/ live K x /\ x=y) ->
       mates (relnamed f L) (relnamed f R) (g x) (h y) \/ live F (g x) /\ g x=h y).
Proof.
 destruct (fresh_copy (op_context outer) (verts G++verts G')) as [K' [k [O [M N]]]].
 destruct (freshened inner (var_names K')) as [f [I [A [P0 [Q0 [Y1 Y2]]]]]].
 pose proof (along_transport input_left P0) as D0.
 pose proof (along_transport input_right Q0) as E0.
 assert (Y:forall x,live (relab f G) x -> ~live K' x) by
   (intros;apply N;apply in_or_app;auto).
 assert (Y':forall x,live (relab f G') x -> ~live K' x) by
   (intros;apply N;apply in_or_app;auto).
 assert (P1:forall x,live (relnamed f P) x -> ~live K' x).
 { intros x X;apply Y. rewrite (out1 A) in X. apply output_live in X;tauto. }
 assert (Q1:forall x,live (relnamed f Q) x -> ~live K' x).
 { intros x X;apply Y'. rewrite (out2 A) in X. apply output_live in X;tauto. }
 destruct (move_board D0 M (op_context outer) O (op_left outer) P1) as [H [W1 [g R1]]].
 destruct (move_board E0 M (op_context outer) O (op_right outer) Q1) as [H' [V1 [h R2]]].
 pose proof (move_op A outer D0 E0 M R1 R2 O) as T1.
 pose proof (move_modes A D0 E0 M R1 R2 mode) as T2.
 pose proof (typed (proj1 (proj1 (proj2 (proj2 (first_ok A)))))) as B1.
 pose proof (typed (proj1 (proj1 (proj2 (proj2 (second_ok A)))))) as B2.
 destruct (stage_unindexed A T1 T2 Y Y' (@avoids_fresh _ _ _ B1 Y1) (@avoids_fresh _ _ _ B2 Y2))
    as [F [S [T [U [U' [Z [I1 [I2 [J1 J2]]]]]]]]].
 pose proof (equiv_data (new_output R1) I1 (board_output_ok (new_valid R1)) (board_output_ok (op_left Z))) as X1.
 pose proof (equiv_data (new_output R2) I2 (board_output_ok (new_valid R2)) (board_output_ok (op_right Z))) as X2.
 exists f,F,S,T,U,U',g,h. split;[exact I|]. split;[exact Z|].
 split;[exact X1|]. split;[exact X2|]. split.
 - intros A1 A2. exact (J1 (relab_uniform f I A1) (move_uniform D0 E0 R1 R2 A2)).
 - intros x y X L0. apply J2;[exact (Transport.image X1 _ X)|].
   destruct L0 as [C0|[K0 <-]].
   + left. rewrite (part_input R1 _ (proj1 (proj1 C0))),
        (part_input R2 _ (proj1 (proj1 (proj2 C0)))).
     exact (move_mate D0 E0 C0).
   + right. rewrite (part_context R1 _ K0),(part_context R2 _ K0).
     split;[exact (Transport.image M _ K0)|auto].
Qed.

Theorem step87_indexed X Y (O1:graph_of X=output J W) (O2:graph_of Y=output J' V)
 (O:traces D E K X Y) :
 exists f X' Y' F S T U U',
    (forall a b,f a=f b -> a=b) /\
    extension (relnamed f L) (relnamed f R) X' Y' F S T U U' eta /\
    renaming X X' /\ renaming Y Y' /\
    (uniform_pair L R B B' -> uniform_pair D E W V ->
       uniform_pair (relnamed f L) (relnamed f R) U U').
Proof.
 destruct step87 as [f [F [S [T [U [U' [g [h [I [A [P1 [P2 [B1 B2]]]]]]]]]]]]].
 rewrite <- O1 in P1,B2. rewrite <- O2 in P2.
 destruct (transport_names X (board_output_ok (op_left A)) P1) as [X' [R1 N1]].
 destruct (transport_names Y (board_output_ok (op_right A)) P2) as [Y' [R2 N2]].
 exists f,X',Y',F,S,T,U,U'. split;auto. split.
 - apply (pick_residual A R1 R2). split.
   + exact (align_merge (along_rev N1) (align_merge (proj1 O) (along_align N2))).
   + intros x y M. destruct (root_source (proj1 N1) (proj1 M)) as [u [X0 <-]],
        (root_source (proj1 N2) (proj1 (proj2 M))) as [v [Y0 <-]].
     apply B2;[apply X0|]. apply (proj2 O).
     exact (mate_cat (name_image N1 X0) (mate_cat M (mate_rev (name_image N2 Y0)))).
 - split;[exists g;exact N1|]. split;[exists h;exact N2|exact B1].
Qed.
End Monotone.

(* The named one-step relation also includes sharing. Uniformity of
   the outer bindings suffices without inspecting the inner witness. *)
Theorem uniform_named_steps rules (V0:variants rules) D E X Y K J J' W V mu
 (A:named_steps rules D E) (O:extension D E X Y K J J' W V mu)
 (H:uniform_pair D E W V) : named_steps rules X Y.
Proof.
 destruct A as [I|[L [R [P [Q [T [[C [G [G' [B [B' [eta A]]]]]] [[d I] [e I']]]]]]]]].
 - left;exact (indexed_extension O I).
 - destruct (@step87_indexed L R P Q D E C G G' K J J' B B' W V eta mu d e
      A I I' (drop_residual O) (or_introl H) X Y (out1 O) (out2 O)
      (conj (residual O) (inherited O)))
     as [f [X' [Y' [F [S [T' [U [U' [N [Z [M [M' _]]]]]]]]]]]].
   right;exists (relnamed f L),(relnamed f R),X',Y'.
   split;[exact (V0 L R f T N)|]. split;[exists F,S,T',U,U',eta;auto|auto].
Qed.
