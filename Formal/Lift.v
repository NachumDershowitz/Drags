(* Lift a conversion through a one-frame cut. The freshening takes place
   independently at each link, so conversion lengths need not be bounded. *)
From Coq Require Import List Arith Bool.
Require Import Sharing Indexed ChurchRosser Interface Frames Draw Reattach
 Monotonicity BoundNames Protocol.
Set Implicit Arguments.

Lemma free_unrooted f D : free (remove_label f) D -> unrooted f D.
Proof.
 intros A x X. destruct (label D x) eqn:L;auto. unfold retained. rewrite (A x n X L);auto.
Qed.
Lemma free_index f D E (A:indexed D E) (U:free (remove_label f) D) :
 unrooted f E.
Proof.
 intros y Y. destruct (proj2 (proj1 (proj2 A)) _ Y) as [x M].
 rewrite <- (proj1 (proj2 (proj2 (bisim_step (proj2 (proj2 A) _ _ M))))).
 exact (@free_unrooted f D U _ (proj1 M)).
Qed.
Lemma relab_toll (D:named) g (T:exact_names D (relnamed g D)) a :
 demand (relnamed g D) a=toll D a.
Proof.
 unfold demand,toll. f_equal. apply filter_ext_in. intros x X.
 rewrite <- (proj1 (proj2 (proj1 T) x (incoming_live (well D) x X)));auto.
Qed.
Lemma draw_index f D E P Q (A:indexed D E) (B:drawn f D P) (C:drawn f E Q) :
 indexed P Q.
Proof.
 destruct B as [c [B _]],C as [d [C _]]. exact (frames_preserve B C A).
Qed.
Lemma uniform_by_label D C J W E C' J' V (A:board_ok D C J W) (A':board_ok E C' J' V)
 (beta:nat->option nat)
 (F:forall x a,live D x->label D x=inr a->W x=beta a)
 (F':forall x a,live E x->label E x=inr a->V x=beta a)
 x y t u (X:live D x) (Y:live E y) (L:label D x=label E y)
 (K:W x=Some t) (K':V y=Some u) : t=u.
Proof.
 destruct (Wiring.typed (proj1 (proj1 (proj2 (proj2 A)))) x K) as [_ [[a B] _]].
 change (label J x=inr a) in B. rewrite (proj2 (part_left (proj1 A) _ X)) in B.
 rewrite (F x a X B) in K. rewrite L in B. rewrite (F' y a Y B) in K'. congruence.
Qed.
Lemma uniform_modes D E X Y K J J' W V mu C B
 (A:extension D E X Y K J J' W V mu) (H:uniform D E W V) :
 modes D E C K B W V.
Proof.
 destruct H as [beta [F G]].
 pose proof (first_ok A) as T. pose proof (second_ok A) as U.
 left;split;[exact (@uniform_by_label _ _ _ _ _ _ _ _ T T beta F F)|].
 split;[exact (@uniform_by_label _ _ _ _ _ _ _ _ U U beta G G)|].
 exact (@uniform_by_label _ _ _ _ _ _ _ _ T U beta F G).
Qed.
(* Passive vertices of the outer context survive in the result. This
   allows all their labels to be avoided before choosing the context. *)
Lemma fresh_labels D C G B E K J W (P X:named) FL
 (I:board_ok D C G B) (U:board_ok E K J W) (O:graph_of X=output J W)
 (R:indexed P X) (A:avoids_labels G B (var_names P))
 (H:forall x a y, live K x -> label K x=inr a -> W x=Some y -> ~In a FL)
 (M:incl (active G B) FL) : CoherentStages.fresh_for G B K.
Proof.
 intros x y T Z T' L.
 destruct Z as [t Z].
 destruct (Wiring.typed (proj1 (proj1 (proj2 (proj2 I)))) x Z) as [_ [[a B1] _]].
 change (label G x=inr a) in B1.
 assert (D0:Wiring.dead B x) by (exists t;auto).
 assert (B2:label K y=inr a) by congruence.
 destruct (W y) eqn:N.
 - apply (H _ _ _ T' B2 N). apply M,active_bound. exists x. split;auto.
   split;auto. apply Wiring.keep_iff;auto.
 - apply (A x a T D0 B1). apply has_name.
   apply (proj2 (proj1 (proj2 (share_face R)) a)). exists y.
   rewrite O. destruct (part_right (proj1 U) _ T') as [Y L'].
   split;[apply output_live;split;auto;unfold keep,Wiring.keep;rewrite N;auto|].
   change (label J y=inr a);congruence.
Qed.
Section LiftCut.
Context {rules:Rel named} {f:plan} {zs:list nat}.
Hypotheses (V:variants rules) (I:count f=1) (Z:enumerates f zs)
 (T:forall a,remove_label f a=true -> exists z,redirect f 0 a=inr z /\ outside f 0 z)
 (N:passive f).
Lemma bound_at D : binds_out f D.
Proof. intros a _ H. auto. Qed.
Lemma lift_link D E P Q :
 free (remove_label f) D -> free (remove_label f) E ->
 link rules (remove_label f) D E ->
 budget f D zs -> drawn f D P -> drawn f E Q ->
 convert (named_steps rules) P Q.
Proof.
 intros U U' [M|[[L [R [rule [C [G [G' [B [B' [eta A]]]]]]]]] tolls]] J Draw1 Draw2.
 - apply one_step;left;left;exact (draw_index M Draw1 Draw2).
 - destruct (freshened A (var_names P)) as [g [gi [inner [d [e [avoid avoid']]]]]].
   pose proof (rename_index (reindex_rename d)) as dd.
   pose proof (rename_index (reindex_rename e)) as ee.
   pose proof (transfer_sound (plan_sound Draw1) (share_face dd)) as sound.
   pose proof (budget_transfer (proj1 (proj2 dd)) J) as cost.
   assert (eqt:forall a,remove_label f a=true ->
           demand (relnamed g D) a=demand (relnamed g E) a).
   { intros a W. rewrite (relab_toll d),(relab_toll e);auto. }
   set (FV:=verts (relab g G)++verts (relab g G')).
   set (FL:=active (relab g G) B++active (relab g G') B').
   destruct (reattach FV FL I Z sound (residual inner)
     (free_index f dd U) (free_index f ee U') (bound_at _) (bound_at _) N cost eqt)
    as [X [Y [K [S [S' [W [W' [mu [outer [DX [DY [uniformW [clearV clearL]]]]]]]]]]]]].
   pose proof (draw_index dd Draw1 DX) as X0.
   pose proof (draw_index ee Draw2 DY) as Y0.
   assert (a:forall x,live (relab g G) x -> ~live K x).
   { intros x H H'. apply (clearV x H'),in_or_app;auto. }
   assert (b:forall x,live (relab g G') x -> ~live K x).
   { intros x H H'. apply (clearV x H'),in_or_app;auto. }
   assert (c:CoherentStages.fresh_for (relab g G) B K).
   { eapply (fresh_labels (first_ok inner) (first_ok outer) (out1 outer) X0 avoid clearL).
     intros u H. apply in_or_app;auto. }
   assert (c':CoherentStages.fresh_for (relab g G') B' K).
   { eapply (fresh_labels (second_ok inner) (first_ok outer) (out1 outer) X0 avoid' clearL).
     intros u H. apply in_or_app;auto. }
   destruct (lemma87 inner outer (uniform_modes C B outer uniformW) a b c c')
      as [X' [Y' [F [J1 [J2 [W1 [W2 [Out [P1 [P2 _]]]]]]]]]].
   eapply go;[left;left;exact X0|].
   eapply go with (y:=Y);[|apply one_step;right;left;exact Y0].
   left;right;exists (relnamed g L),(relnamed g R),X',Y'.
   split;[exact (V g rule gi)|]. split;[exists F,J1,J2,W1,W2,eta;exact Out|].
   split;apply reindex_rename;auto.
Qed.
Lemma link_aligned D E (H:link rules (remove_label f) D E) : aligned D E.
Proof.
 destruct H as [A|[[L [R [_ [C [G [G' [B [B' [eta A]]]]]]]]] _]].
 - apply A.
 - exact (residual A).
Qed.
Lemma rev_align D E (A:aligned D E) : aligned E D.
Proof.
 destruct A as [F G]. split.
 - intros y Y. destruct (G _ Y);eauto using mate_rev.
 - intros x X. destruct (F _ X);eauto using mate_rev.
Qed.
Lemma lift_path D E P Q :
 budget f D zs -> drawn f D P -> drawn f E Q ->
 travel rules (remove_label f) D E -> convert (named_steps rules) P Q.
Proof.
 intros J A B [_ [_ H]]. revert P J A.
 induction H as [x|x y z Step Tail IH];intros P J A.
 - apply one_step;left;left;exact (draw_index (named_refl x) A B).
 - assert (L:aligned x y).
   { destruct Step as [[_ [_ K]]|[_ [_ K]]];[|apply rev_align];exact (link_aligned K). }
   assert (U:free (remove_label f) y) by (destruct Step;tauto).
   pose proof (cut_transfer I (plan_sound A) L (free_unrooted f U) (bound_at y)) as S.
   destruct (plan_drawn S) as [R C].
   pose proof (budget_transfer L J) as J'.
   eapply chain;[|exact (IH B R J' C)].
   destruct Step as [[D1 [D2 M]]|[D2 [D1 M]]].
   + exact (lift_link D1 D2 M J A C).
   + apply conv_sym;exact (lift_link D2 D1 M J' C A).
Qed.
End LiftCut.

Theorem lift_travel rules f zs D E P Q :
 variants rules -> count f=1 -> enumerates f zs ->
 (forall a,remove_label f a=true -> exists z,redirect f 0 a=inr z /\ outside f 0 z) ->
 passive f -> budget f D zs -> drawn f D P -> drawn f E Q ->
 Protocol.travel rules (remove_label f) D E -> convert (named_steps rules) P Q.
Proof. intros. eapply lift_path;eauto. Qed.
