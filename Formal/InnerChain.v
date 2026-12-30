(* Following a selected chain on the left certifies the pointed value
   on both sides. Only the selected chain is used for induction. *)
From Coq Require Import List Arith Lia Bool.
Require Import Sharing Indexed Interface RootMaps Frames Single InnerDrawing.
Set Implicit Arguments.
Section Cross.
Context {D E P Q:named} {C G H:graph} {W V:board} {eta:nat->nat}.
Variable A:extension D E P Q C G H W V eta.
Variable F:face D E.
Let L:=first_ok A.
Let R:=second_ok A.
Let LS:=proj1 L.
Let RS:=proj1 R.
Let LW:=proj1 (proj1 (proj2 (proj2 L))).
Let RV:=proj1 (proj1 (proj2 (proj2 R))).
Let Qcoh:=proj1 (proj2 (proj2 (proj2 R))).
Lemma match_keep x y a : live D x -> live E y -> label D x=inr a -> label E y=inr a ->
 keep W x=keep V y.
Proof.
 intros X Y J K. pose proof (proj1 (compat A) x y a X Y J K).
 unfold keep,Wiring.keep. destruct (W x),(V y);simpl in *;tauto.
Qed.
Lemma context_keep x : live C x -> keep W x=keep V x.
Proof.
 intro X. unfold keep,Wiring.keep. rewrite (proj2 (compat A) x X). now destruct (W x).
Qed.
Lemma right_keep x y : corr D E C x y -> W x=None -> keep V y=true.
Proof.
 intros [M|[U ->]] K.
 - destruct (V y) as [z|] eqn:Z;[|apply keep_iff;auto].
   destruct (Wiring.typed RV y Z) as [_ [[a T] _]].
   pose proof (proj1 (proj1 M)) as X.
   pose proof (proj1 (proj1 (proj2 M))) as Y.
   change (label H y=inr a) in T. rewrite (proj2 (part_left RS _ Y)) in T.
   rewrite <-(@match_keep x y a X Y (proj2 (proj2 (proj2 (proj2 F)) x y M a) T) T).
   apply keep_iff;auto.
 - rewrite <- (context_keep y U);apply keep_iff;auto.
Qed.

Definition points_to (y z:nat) :=
 place D C W (address_of D C z) z /\
 right_place E C V Q (resolve H V y) (address_of D C z).
Lemma point_stop x y : corr D E C x y -> W x=None -> points_to y x.
Proof.
 intros M K. pose proof (right_keep M K) as Ky.
 assert (J:place D C W (address_of D C x) x).
 { split;[apply keep_iff;auto|]. unfold address_of.
   destruct M as [M|[U Z]].
   - destruct in_dec;[left;auto|right;split;[apply M|reflexivity]].
   - destruct in_dec;[left;auto|contradiction (n U)]. }
 split;[exact J|]. exists y. split.
 - split;[exact Ky|]. unfold address_of. destruct M as [M|[U ->]].
   + destruct in_dec as [T|T].
     * exfalso. exact (separate LS (proj1 (proj2 L)) x (proj1 (proj1 M)) T).
     * right. split;[exact (proj1 (proj2 M))|rewrite (proj1 (proj2 (proj2 M)));auto].
   + destruct in_dec;[left;auto|contradiction (n U)].
 - rewrite (resolve_id _ _ _ Ky). apply bisim_refl;[apply well|].
   rewrite (out2 A);apply output_live;split;auto.
   destruct M as [M|[U ->]].
   + exact (proj1 (part_left RS y (proj1 (proj1 (proj2 M))))).
   + exact (proj1 (part_right RS y U)).
Qed.
Lemma input_first x y a t z : live D x -> live E y ->
 label D x=inr a -> label E y=inr a ->
 W x=Some t -> points_to t z -> points_to y z.
Proof.
 intros X Y J K B [T [u [U R0]]].
 pose proof (proj1 (compat A) x y a X Y J K) as M.
 rewrite B in M; destruct (V y) as [v|] eqn:YV;[|contradiction].
 split;[exact T|]. exists u;split;auto.
 eapply bisim_trans;[|exact R0]. rewrite (out2 A).
 unfold resolve. rewrite (Wiring.rho_step y RV YV).
 apply (Lemma47_coherent Qcoh).
 apply (lift_ctx (ctx_ok A) RS RS);apply bisim_sym;exact M.
Qed.
Lemma point_step x t z : W x=Some t ->
 (forall v,corr D E C t v -> points_to v z) ->
 forall y,corr D E C x y -> points_to y z.
Proof.
 intros B I y [M|[U ->]].
 - pose proof (proj1 (proj1 M)) as X.
   pose proof (proj1 (proj1 (proj2 M))) as Y.
   destruct (Wiring.typed LW x B) as [_ [[a T] _]].
   change (label G x=inr a) in T. rewrite (proj2 (part_left LS _ X)) in T.
   eapply input_first;[exact X|exact Y|exact T| |exact B|].
   + apply (proj1 (proj2 (proj2 (proj2 F)) x y M a));auto.
   + apply I. right. split;auto. exact (proj1 (proj2 (proj2 (proj2 (proj2 L)))) x t X B).
 - pose proof (proj2 (proj2 (proj2 (proj2 (proj2 L)))) y t U B) as X.
   specialize (I _ (or_introl (eta_mate A X))).
   assert (Y:V y=Some (eta t)) by (rewrite (proj2 (compat A) _ U),B;auto).
   unfold points_to,resolve in *. rewrite (Wiring.rho_step y RV Y);auto.
Qed.
Lemma followed x z : Wiring.ge W x z -> W z=None ->
 forall y,corr D E C x y -> points_to y z.
Proof.
 intros [->|U];[intros;apply point_stop;auto|].
 induction U as [x t T|x t z T _ IH].
 - intros K. apply (point_step T). intros;apply point_stop;auto.
 - intros K. apply (point_step T);auto.
Qed.
Lemma context_chain x (X:live C x) : points_to x (resolve G W x).
Proof.
 eapply followed;[apply Wiring.resolves|apply Wiring.terminal;exact LW|right;auto].
Qed.
Lemma binding_chain x y a : live D x -> live E y ->
 label D x=inr a -> label E y=inr a -> keep W x=false ->
 points_to y (resolve G W x).
Proof.
 intros X Y K T B. apply Wiring.keep_iff in B. destruct B as [u J].
 unfold resolve. rewrite (Wiring.rho_step x LW J).
 eapply input_first;[exact X|exact Y|exact K|exact T|exact J|].
 apply context_chain. exact (proj1 (proj2 (proj2 (proj2 (proj2 L)))) x u X J).
Qed.
End Cross.
