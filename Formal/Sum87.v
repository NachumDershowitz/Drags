(* Unindexed sum monotonicity. Neither the original step nor the
   enlarged step needs to have any residual root-map. *)
From Coq Require Import List Arith Bool Lia Permutation.
Require Import Wiring Sharing Sums Product CoherentStages Indexed Interface
 FiniteStages Monotonicity BoundNames Pair87 OperationTransport Step87.
Require Fresh.
Set Implicit Arguments.
Section Alpha.
Context {L R:named} {C G G':graph} {B B':board} {eta:nat->nat}.
Variable A:operation L R C G G' B B' eta.

Theorem relab_op f (I:forall a b,f a=f b->a=b) :
 operation (relnamed f L) (relnamed f R)
     (relab f C) (relab f G) (relab f G') B B' eta.
Proof.
 constructor.
 - apply relab_ok;exact (op_context A).
 - exact (relab_board f I (op_left A)).
 - exact (relab_board f I (op_right A)).
 - exact (op_align A).
 - exact (op_map A).
 - split;[|exact (proj2 (op_compat A))]. intros x y a X Y U V.
   change (letter f (label L x)=inr a) in U.
   change (letter f (label R y)=inr a) in V.
   assert (J:label L x=label R y) by (apply (letter_inv f I);congruence).
   destruct (label L x) eqn:K;[discriminate|].
   pose proof (proj1 (op_compat A) x y _ X Y K (eq_sym J)) as O.
   destruct (B x),(B' y);simpl in *;auto using relab_bisim.
Qed.
Lemma op_presence x y (X:live G x) (Y:live G' y) (T:label G x=label G' y) :
 keep B x=keep B' y.
Proof.
 pose proof (proj1 (op_left A)) as P. pose proof (proj1 (op_right A)) as Q.
 assert (M:forall z,live C z -> keep B z=keep B' z).
 { intros z Z. unfold keep,Wiring.keep. rewrite (proj2 (op_compat A) z Z). destruct (B z);auto. }
 destruct (part_cases P _ X) as [L1|C1].
 - destruct (part_cases Q _ Y) as [R1|C1].
   + pose proof (proj2 (part_left P _ L1)) as L2.
     pose proof (proj2 (part_left Q _ R1)) as R2.
     pose proof (inactive A x y L1 R1 ltac:(congruence)).
     unfold keep,Wiring.keep. destruct (B x),(B' y);auto;intuition congruence.
   + rewrite <- (M _ C1). destruct (part_right P _ C1) as [K K1].
     pose proof (proj2 (part_right Q _ C1)).
     exact (proj1 (proj1 (proj2 (proj2 (proj2 (op_left A))))) x y X K ltac:(congruence)).
 - rewrite (M _ C1). destruct (part_right Q _ C1) as [K K1].
   pose proof (proj2 (part_right P _ C1)).
   exact (proj1 (proj1 (proj2 (proj2 (proj2 (op_right A))))) x y K Y ltac:(congruence)).
Qed.
End Alpha.
Theorem freshen_operation {L R C G G' B B' eta}
 (A:operation L R C G G' B B' eta) (D E:named) (O:graph_of D=output G B) (O':graph_of E=output G' B') (zs:list nat) :
 exists f, (forall a b,f a=f b->a=b) /\
 operation (relnamed f L) (relnamed f R)
     (relab f C) (relab f G) (relab f G') B B' eta /\
 exact_names D (relnamed f D) /\ exact_names E (relnamed f E) /\
 avoids_labels (relab f G) B zs /\ avoids_labels (relab f G') B' zs.
Proof.
 set (M:=(active G B++active G' B')%list).
 destruct (Fresh.high (M++var_names D++var_names E++zs)) as [n H].
 assert (J:forall a,In a M -> a<n) by (intros;apply H;apply in_or_app;auto).
 assert (I:forall a b,exchange M n a=exchange M n b -> a=b).
 { intros a b T. rewrite <- (@exchange_invol M n J a),T. apply exchange_invol;auto. }
 exists (exchange M n). split;auto. split;[exact (relab_op A _ I)|].
 assert (N:forall a,In a zs -> a<n) by (intros;apply H;rewrite !in_app_iff;auto).
 split;[|split;[|split;apply far_exchange;auto;intros a T;apply in_or_app;auto]].
 - apply quiet_exchange;[|intros;apply H;rewrite !in_app_iff;auto].
   intros a T. apply has_name in T as [x [X L0]]. unfold M. rewrite in_app_iff.
   pose proof (@untouched D G G' B B' O (proj1 (proj1 (proj2 (proj2 (proj2 (op_left A))))))
      (op_presence A) x a X L0). tauto.
 - apply quiet_exchange;[|intros;apply H;rewrite !in_app_iff;auto].
   intros a T. apply has_name in T as [x [X L0]]. unfold M. rewrite in_app_iff.
   pose proof (@untouched E G' G B' B O' (proj1 (proj1 (proj2 (proj2 (proj2 (op_right A))))))
      (fun y z Y Z J=>eq_sym (op_presence A z y Z Y (eq_sym J))) x a X L0). tauto.
Qed.

Definition id_named G (O:graph_ok G) := @Named G (fun x=>x) O (fun x y _ _ E=>E).
Lemma enlarged_board L C G K F S B
 (A:board_ok L C G B) (k:graph_ok K) (s:graph_ok S) (w:graph_ok F)
 (I:beside C K F) (J:beside G K S) (N:fresh_for G B K) (l:graph_ok L) :
 board_ok L F S B /\ beside (output G B) K (output S B).
Proof.
 destruct A as [P [g [U [Q [D E]]]]].
 pose proof (proj1 (local_valid J s k (typed (proj1 U))) U) as V.
 split;[|exact (local_sum J s k g U V)].
 split;[exact (regroup_beside l w g s P I J)|]. split;auto.
 split;auto. split;[exact (local_coherence J s k g U V N Q)|]. split.
 - intros x y X Y. exact (proj1 (whole_left I _ (D x y X Y))).
 - intros x y X Y. destruct (part_cases I _ X) as [M|M];[exact (E _ _ M Y)|].
   pose proof (outside_free J s (typed (proj1 U)) _ M);congruence.
Qed.
Lemma enlarge_operation L R C G G' K B B' eta
 (A:operation L R C G G' B B' eta)
 (k:graph_ok K) (N:forall x,live G x -> ~live K x) (N':forall x,live G' x -> ~live K x)
 (Y:fresh_for G B K) (Y':fresh_for G' B' K) :
 exists F S T,operation L R F S T B B' eta /\ beside (output G B) K (output S B) /\
   beside (output G' B') K (output T B') /\ (forall x,live C x -> live F x) /\
   (forall x,live K x -> live F x).
Proof.
 assert (M:forall x,live C x -> ~live K x) by
     (intros x X;apply N;apply (whole_right (proj1 (op_left A)) _ X)).
 destruct (combined_sum (op_context A) k M) as [w I].
 destruct (combined_sum (proj1 (proj2 (op_left A))) k N) as [s J].
 destruct (combined_sum (proj1 (proj2 (op_right A))) k N') as [t J'].
 destruct (enlarged_board (op_left A) k s w I J Y (well L)) as [P Q].
 destruct (enlarged_board (op_right A) k t w I J' Y' (well R)) as [P' Q'].
 exists (Fresh.combine C K),(Fresh.combine G K),(Fresh.combine G' K). split.
 - constructor;auto;[exact (op_align A)|exact (op_map A)|]. split.
   + intros x y a X X' H H'. pose proof (proj1 (op_compat A) x y a X X' H H') as T.
     destruct (B x),(B' y);simpl in *;auto;try contradiction.
     exact (lift_left (op_context A) (op_context A) I I T).
   + intros x X. destruct (part_cases I _ X) as [Z|Z];[apply (proj2 (op_compat A));auto|].
     rewrite (outside_free J s (typed (proj1 (proj1 (proj2 (proj2 (op_left A)))))) _ Z).
     rewrite (outside_free J' t (typed (proj1 (proj1 (proj2 (proj2 (op_right A)))))) _ Z);auto.
 - split;auto. split;auto. split;intros x X;[apply (whole_left I _ X)|apply (whole_right I _ X)].
Qed.

Lemma choose_sum_map D E K K' G H i k
 (A:graph_ok D) (B:graph_ok K) (C:graph_ok G) (U:beside D K G) (V:beside E K' H)
 (I:equimorphism D E i) (J:equimorphism K K' k) :
 exists g,equimorphism G H g /\ (forall x,live D x -> g x=i x) /\
   (forall x,live K x -> g x=k x).
Proof.
 set (g:=Fresh.choose D i k).
 assert (P:forall x,live D x -> g x=i x) by (intros;apply Fresh.own;auto).
 assert (Q:forall x,live K x -> g x=k x).
 { intros x X. apply Fresh.other. intro Y;exact (separate U C _ Y X). }
 exists g;split;[exact (joined_equimorphism g A B U V I J P Q)|auto].
Qed.
Theorem sum87 L R C G G' B B' eta D E K X Y i j
 (A:operation L R C G G' B B' eta)
 (I:equimorphism D (output G B) i) (J:equimorphism E (output G' B') j)
 (U:beside D K X) (V:beside E K Y)
 (d:graph_ok D) (e:graph_ok E) (k:graph_ok K) (x0:graph_ok X) (y0:graph_ok Y) :
 exists f F S T g h,
 (forall a b,f a=f b->a=b) /\
 operation (relnamed f L) (relnamed f R) F S T B B' eta /\
 equimorphism X (output S B) g /\ equimorphism Y (output T B') h /\
 (uniform_pair L R B B' -> uniform_pair (relnamed f L) (relnamed f R) B B') /\
 (forall x y,(live D x /\ live E y /\
    (mates L R (i x) (j y) \/ live C (i x) /\ i x=j y)) \/ (live K x /\ x=y) ->
    mates (relnamed f L) (relnamed f R) (g x) (h y) \/ live F (g x) /\ g x=h y).
Proof.
 destruct (fresh_copy k (verts G++verts G')) as [K' [a [O [M N]]]].
 set (P:=id_named (board_output_ok (op_left A))).
 set (Q:=id_named (board_output_ok (op_right A))).
 destruct (freshen_operation A P Q eq_refl eq_refl (var_names K'))
    as [f [T0 [A1 [P1 [Q1 [R1 R2]]]]]].
 pose proof (typed (proj1 (proj1 (proj2 (proj2 (op_left A1)))))) as B1.
 pose proof (typed (proj1 (proj1 (proj2 (proj2 (op_right A1)))))) as B2.
 assert (N1:forall x,live (relab f G) x -> ~live K' x) by
   (intros;apply N;apply in_or_app;auto).
 assert (N2:forall x,live (relab f G') x -> ~live K' x) by
   (intros;apply N;apply in_or_app;auto).
 destruct (enlarge_operation A1 O N1 N2 (@avoids_fresh _ _ _ B1 R1) (@avoids_fresh _ _ _ B2 R2))
    as [F [S [T [Z [U1 [V1 [S1 S2]]]]]]].
 pose proof (equiv_data I (proj1 P1) (well P) (well (relnamed f P))) as I'.
 pose proof (equiv_data J (proj1 Q1) (well Q) (well (relnamed f Q))) as J'.
 destruct (choose_sum_map d k x0 U U1 I' M) as [g [G0 [C1 C2]]].
 destruct (choose_sum_map e k y0 V V1 J' M) as [h [H0 [C3 C4]]].
 exists f,F,S,T,g,h. split;auto. split;auto. split;auto. split;auto.
 split;[exact (relab_uniform f T0)|].
 intros x y [[X1 [X2 Q0]]|[K0 <-]].
 - rewrite (C1 _ X1),(C3 _ X2). destruct Q0 as [Z1|[Z1 Z2]];[left;exact Z1|].
   right;split;[exact (S1 _ Z1)|auto].
 - rewrite (C2 _ K0),(C4 _ K0). right;split;[apply S2;exact (Transport.image M _ K0)|auto].
Qed.
