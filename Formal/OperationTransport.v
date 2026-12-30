(* Change both summands of an outer extension independently. Surviving
   root names are transported separately from vertex identifiers. *)
From Coq Require Import List Arith Lia Permutation.
Require Import Wiring Sharing Sums Product Indexed Interface FiniteStages Monotonicity
 Pair87.
Require Fresh Transport RootMaps TermTransport QuotientBoard.
Set Implicit Arguments.

Definition along (D E:named) i := equimorphism D E i /\
 forall x,rooted D x -> name D x=name E (i x).
Lemma root_image D E i (I:equimorphism D E i) x : rooted D x -> rooted E (i x).
Proof.
 intros [X U];split;[exact (Transport.image I _ X)|].
 rewrite <- (proj1 (proj2 (proj2 I _ X)));auto.
Qed.
Lemma name_image D E i (I:along D E i) x (X:rooted D x) : mates D E x (i x).
Proof.
 split;[exact X|split;[exact (root_image (proj1 I) X)|]].
 split;[apply I;auto|exact (proj1 (proj2 (proj2 (proj1 I) _ (proj1 X))))].
Qed.
Lemma root_source D E i (I:equimorphism D E i) y (Y:rooted E y) :
 exists x, rooted D x /\ i x=y.
Proof.
 destruct Y as [Y U]. destruct (TermTransport.preimage_live I _ Y) as [x [X <-]].
 exists x. split;auto. split;auto. rewrite (proj1 (proj2 (proj2 I _ X)));auto.
Qed.
Lemma align_merge D E F (A:aligned D E) (B:aligned E F) : aligned D F.
Proof.
 split.
 - intros x X. destruct (proj1 A _ X) as [y M]. destruct (proj1 B _ (proj1 (proj2 M))) as [z N].
   exists z;exact (mate_cat M N).
 - intros z Z. destruct (proj2 B _ Z) as [y M]. destruct (proj2 A _ (proj1 M)) as [x N].
   exists x;exact (mate_cat N M).
Qed.
Lemma along_align D E i (I:along D E i) : aligned D E.
Proof. apply (proj1 (proj2 (rename_index (ex_intro _ i I)))). Qed.
Lemma along_rev D E i (I:along D E i) : aligned E D.
Proof. apply (proj1 (proj2 (named_sym (rename_index (ex_intro _ i I))))). Qed.
Lemma transport_names (X:named) H g (h:graph_ok H) (I:equimorphism X H g) :
 exists Y:named,graph_of Y=H /\ along X Y g.
Proof.
 set (N:=fun y=>name X (QuotientBoard.preimage (verts X) g y)).
 assert (M:forall x,rooted X x -> name X x=N (g x)).
 { intros x [A B];unfold N. rewrite (Transport.back h I _ A);auto. }
 assert (D:forall u v,rooted H u -> rooted H v -> N u=N v -> u=v).
 { intros u v U V. destruct (root_source I U) as [x [A <-]],(root_source I V) as [y [B <-]].
   rewrite <- (M _ A),<- (M _ B). intro T. rewrite (distinct X A B T);auto. }
 exists (@Named H N h D). split;[reflexivity|split;auto].
Qed.
Lemma along_transport D E i F (I:along D E i) (A:exact_names E F) : along D F i.
Proof.
 split.
 - split.
   + eapply Permutation_trans;[exact (proj1 (proj1 I))|].
     apply NoDup_Permutation;[apply (once (well E))|apply (once (well F))|apply A].
   + intros x X. destruct (proj2 (proj1 I) x X) as [P [Q R]],
       (proj2 (proj1 A) _ (Transport.image (proj1 I) _ X)) as [T [U V]].
     split;[congruence|split;congruence].
 - intros x X;rewrite <- (proj2 A), (proj2 I _ X);auto.
Qed.

Lemma local_map D E G H d g (B:intact D G) (C:intact E H)
 (A:graph_ok D) (M:equimorphism D E d) (J:forall x,live D x -> g x=d x) x (X:live D x) :
 label G x=label H (g x) /\ roots G x=roots H (g x) /\ map g (args G x)=args H (g x).
Proof.
 destruct (B _ X) as [_ [L [U T]]], (C _ (Transport.image M _ X)) as [_ [P [R S]]],
   (proj2 M _ X) as [Y [W V]].
 rewrite (J x X),<- U. rewrite (map_ext_in g d);[split;[congruence|split;congruence]|].
 intros y Z;apply J;exact (closed_args A _ _ X Z).
Qed.
Lemma joined_equimorphism D E K K' G H d k g
 (A:graph_ok D) (B:graph_ok K) (U:beside D K G) (V:beside E K' H)
 (I:equimorphism D E d) (J:equimorphism K K' k)
 (X:forall x,live D x -> g x=d x) (Z:forall x,live K x -> g x=k x) :
 equimorphism G H g.
Proof.
 split.
 - eapply Permutation_trans;[apply Permutation_map,Permutation_sym;exact (proj1 U)|].
   eapply Permutation_trans;[|exact (proj1 V)]. rewrite !map_id,map_app.
   rewrite (map_ext_in g d (verts D) X),(map_ext_in g k (verts K) Z).
   apply Permutation_app;[apply I|apply J].
 - intros x M. destruct (part_cases U _ M) as [P|P].
   + exact (local_map g (whole_left U) (whole_left V) A I X _ P).
   + exact (local_map g (whole_right U) (whole_right V) B J Z _ P).
Qed.

Record moved (D K G:graph) (W:board) (E K' H:graph) (U:board) (d k g:nat->nat) : Prop := {
 new_valid : board_ok E K' H U;
 part_input : forall x,live D x -> g x=d x;
 part_context : forall x,live K x -> g x=k x;
 binding : forall x, live D x -> U (d x)=option_map k (W x);
 attachment : forall x, live K x -> U (k x)=option_map d (W x);
 new_output : equimorphism (output G W) (output H U) g
}.
Lemma move_board (D E:named) K K' G W d k (I:along D E d) (J:equimorphism K K' k)
 (A:graph_ok K) (B:graph_ok K') (P:board_ok D K G W)
 (N:forall x,live E x -> ~live K' x) :
 exists H U g,moved D K G W E K' H U d k g.
Proof.
 destruct (combined_sum (well E) B N) as [H V].
 set (T:=Fresh.combine E K'). set (g:=Fresh.choose D d k).
 assert (Q:forall x,live D x -> g x=d x) by (intros;apply Fresh.own;auto).
 assert (R:forall x,live K x -> g x=k x).
 { intros x X. apply Fresh.other. intro Y;exact (separate (proj1 P) (proj1 (proj2 P)) _ Y X). }
 pose proof (joined_equimorphism g (well D) A (proj1 P) V (proj1 I) J Q R) as Z.
 destruct P as [P [G1 [W1 [W2 [C F]]]]]. set (U:=Transport.rebased T G g W).
 assert (L:forall x, live D x -> U (d x)=option_map k (W x)).
 { intros x X. rewrite <- (Q _ X). unfold U,T.
   rewrite (@Transport.first G _ g W H Z _ (proj1 (whole_left P _ X))).
   destruct (W x) eqn:A0;auto. simpl;f_equal;apply R;eapply C;eauto. }
 assert (L':forall x, live K x -> U (k x)=option_map d (W x)).
 { intros x X. rewrite <- (R _ X). unfold U,T.
   rewrite (@Transport.first G _ g W H Z _ (proj1 (whole_right P _ X))).
   destruct (W x) eqn:A0;auto. simpl;f_equal;apply Q;exact (proj1 (F _ _ X A0)). }
 exists T,U,g. constructor;auto;[|exact (Transport.transport_output G1 H Z W1)].
 split;[exact V|split;[exact H|]]. split;[exact (Transport.transport_valid G1 H Z W1)|].
 split;[exact (Transport.transport_coherent G1 H Z W1 W2)|]. split.
 - intros x y X Y. destruct (TermTransport.preimage_live (proj1 I) _ X) as [a [A0 <-]].
   rewrite (L _ A0) in Y. destruct (W a) eqn:B0;inversion Y.
   exact (Transport.image J _ (C _ _ A0 B0)).
 - intros x y X Y. destruct (TermTransport.preimage_live J _ X) as [a [A0 <-]].
   rewrite (L' _ A0) in Y. destruct (W a) eqn:B0;inversion Y.
   exact (root_image (proj1 I) (F _ _ A0 B0)).
Qed.
Lemma send_choice K K' k W V (A:graph_ok K) (J:equimorphism K K' k)
 (B:extends_choice K W V) : extends_choice K' (option_map k W) (option_map k V).
Proof.
 destruct W as [x|],V as [y|];simpl in *;auto;try contradiction.
 destruct (bisim_step B) as [X [Y _]].
 exact (bisim_trans (bisim_sym (equimorphism_rel J A _ X))
   (bisim_trans B (equimorphism_rel J A _ Y))).
Qed.
Lemma move_mate D E D' E' d e x y (I:along D D' d) (J:along E E' e) (M:mates D E x y) :
 mates D' E' (d x) (e y).
Proof.
 exact (mate_cat (mate_rev (name_image I (proj1 M)))
    (mate_cat M (name_image J (proj1 (proj2 M))))).
Qed.

Lemma uniform_change D E P Q (W V U T:board) d e k
 (I:equimorphism D P d) (J:equimorphism E Q e)
 (A:forall x,live D x -> U (d x)=option_map k (W x))
 (B:forall x,live E x -> T (e x)=option_map k (V x))
 (C:forall x y u v, live D x -> live E y -> label D x=label E y ->
     W x=Some u -> V y=Some v -> u=v) :
 forall x y u v, live P x -> live Q y -> label P x=label Q y ->
     U x=Some u -> T y=Some v -> u=v.
Proof.
 intros x y u v X Y H F G.
 destruct (TermTransport.preimage_live I _ X) as [a [A0 <-]],
    (TermTransport.preimage_live J _ Y) as [b [B0 <-]].
 rewrite A in F;auto. rewrite B in G;auto.
 rewrite <- (proj1 (proj2 I _ A0)), <- (proj1 (proj2 J _ B0)) in H.
 destruct (W a) eqn:Z,(V b) eqn:Z';try discriminate.
 specialize (C a b _ _ A0 B0 H Z Z');simpl in *;congruence.
Qed.
Definition outer_case D E C K (B W V:board) (d e:nat->nat) :=
 uniform_pair D E W V \/
 (distinct_active K W /\
   forall x y u v,live D x -> live E y -> d x=e y ->
   live C (d x) -> B (d x)=None -> W x=Some u -> V y=Some v -> u=v).

Section Move.
Context {L R D E P Q:named} {C G G' K K' J J' H H':graph}
 {B B' W V U T:board} {eta mu d e k g h:nat->nat}.
Variable inner : extension L R P Q C G G' B B' eta.
Variable outer : operation D E K J J' W V mu.
Variable I : along D P d.
Variable I' : along E Q e.
Variable M : equimorphism K K' k.
Variable A : moved D K J W P K' H U d k g.
Variable A' : moved E K J' V Q K' H' T e k h.
Lemma move_op (O:graph_ok K') : operation P Q K' H H' U T (RootMaps.transport P Q).
Proof.
 constructor;auto.
 - exact (new_valid A).
 - exact (new_valid A').
 - exact (residual inner).
 - exact (RootMaps.per_root (residual inner)).
 - split.
   + intros x y a X Y R1 R2.
     destruct (TermTransport.preimage_live (proj1 I) _ X) as [u [X0 <-]],
      (TermTransport.preimage_live (proj1 I') _ Y) as [v [Y0 <-]].
     rewrite (binding A _ X0),(binding A' _ Y0). apply (@send_choice K K' k (W u) (V v) (op_context outer) M).
     apply (proj1 (op_compat outer) _ _ a);auto.
     * rewrite (proj1 (proj2 (proj1 I) u X0));auto.
     * rewrite (proj1 (proj2 (proj1 I') v Y0));auto.
   + intros x X. destruct (TermTransport.preimage_live M _ X) as [z [Z <-]].
     rewrite (attachment A _ Z),(attachment A' _ Z),(proj2 (op_compat outer) z Z).
     destruct (W z) as [y|] eqn:E0;auto.
     pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (op_left outer))))) _ _ Z E0) as Y.
     simpl. f_equal. apply (mate_unique (move_mate I I' (op_map outer Y))).
     apply (RootMaps.per_root (residual inner));exact (root_image (proj1 I) Y).
Qed.
Lemma move_uniform : uniform_pair D E W V -> uniform_pair P Q U T.
Proof.
 intros [X [Y Z]]. split;[|split].
 - exact (uniform_change _ _ _ _ _ (proj1 I) (proj1 I) (binding A) (binding A) X).
 - exact (uniform_change _ _ _ _ _ (proj1 I') (proj1 I') (binding A') (binding A') Y).
 - exact (uniform_change _ _ _ _ _ (proj1 I) (proj1 I') (binding A) (binding A') Z).
Qed.
Lemma move_modes (MM:outer_case D E C K B W V d e) : modes P Q C K' B U T.
Proof.
 destruct MM as [N|[Z N]];[left;apply move_uniform;auto|right;split].
 - intros x y X Y H0 [a A0] [b B0].
   destruct (TermTransport.preimage_live M _ X) as [u [X0 <-]],
      (TermTransport.preimage_live M _ Y) as [v [Y0 <-]].
   rewrite (attachment A _ X0) in A0. rewrite (attachment A _ Y0) in B0.
   rewrite <- (proj1 (proj2 M _ X0)), <- (proj1 (proj2 M _ Y0)) in H0.
   f_equal. apply Z;auto;unfold dead.
   + destruct (W u) eqn:F;[eauto|discriminate].
   + destruct (W v) eqn:F;[eauto|discriminate].
 - intros z u v X J0 F F'.
   assert (X0:live P z).
   { rewrite (out1 inner). apply wire_live. split;[apply (whole_right (proj1 (first_ok inner)) _ X)|auto]. }
   assert (Y0:live Q z).
   { rewrite (out2 inner). apply wire_live. split;[apply (whole_right (proj1 (second_ok inner)) _ X)|].
     apply (survive_C inner);auto. }
   destruct (TermTransport.preimage_live (proj1 I) _ X0) as [x [X1 K1]],
     (TermTransport.preimage_live (proj1 I') _ Y0) as [y [Y1 K2]].
   rewrite <- K1,(binding A _ X1) in F. rewrite <- K2,(binding A' _ Y1) in F'.
   destruct (W x) eqn:W0,(V y) eqn:V0;try discriminate.
   pose proof (N _ _ _ _ X1 Y1 ltac:(congruence) ltac:(congruence) ltac:(congruence) W0 V0).
   simpl in F,F';congruence.
Qed.
End Move.
