(* Interface of Section 7.4. Positivity is existential, including an
   edge from an inaccessible component. *)
From Coq Require Import List Arith Lia Permutation.
Require Import Sharing Indexed ChurchRosser.
Set Implicit Arguments.
Definition occurs G a := exists x, live G x /\ label G x=inr a.
Definition incoming G x := In x (Wiring.heads G).
Definition positive G a := exists x, incoming G x /\ label G x=inr a.
Definition face (D E:named) :=
 aligned D E /\
 (forall a,occurs D a <-> occurs E a) /\
 (forall a,positive D a <-> positive E a) /\
 (forall x y,mates D E x y -> forall a,label D x=inr a <-> label E y=inr a).
Lemma face_self D : face D D.
Proof.
 split; [exact (proj1 (proj2 (named_refl D)))|].
 split; [tauto|]. split; [tauto|]. intros x y M a.
 pose proof (proj1 (proj2 (proj2 (bisim_step (proj2 (proj2 (named_refl D)) _ _ M))))).
 now rewrite H.
Qed.
Lemma face_rev D E : face D E -> face E D.
Proof.
 intros [[A B] [O [P R]]]. split.
 - split;intros; [destruct (B _ H)|destruct (A _ H)]; eauto using mate_rev.
 - split;[intro; symmetry; apply O|]. split;[intro;symmetry;apply P|].
   intros x y M a. symmetry. apply R;apply mate_rev;auto.
Qed.
Lemma face_chain D E F : face D E -> face E F -> face D F.
Proof.
 intros [[A B] [O [P R]]] [[A' B'] [O' [P' R']]]. split.
 - split.
   + intros x X. destruct (A _ X) as [y M]. destruct (A' _ (proj1 (proj2 M))) as [z T].
     exists z;eapply mate_cat;eauto.
   + intros z Z. destruct (B' _ Z) as [y M]. destruct (B _ (proj1 M)) as [x T].
     exists x;eapply mate_cat;eauto.
 - split; [intro a;rewrite O;auto|]. split; [intro a;rewrite P;auto|].
   intros x z M a. destruct (A _ (proj1 M)) as [y Y].
   rewrite (R _ _ Y). apply R'. eapply mate_cat; [apply mate_rev;exact Y|auto].
Qed.
Lemma incoming_live G (g:graph_ok G) x : incoming G x -> live G x.
Proof. unfold incoming,Wiring.heads. rewrite in_flat_map. intros [y [Y X]]. eapply closed_args;eauto. Qed.
Lemma related_arg (R:relation) l k (E:Forall2 R l k) x :
 In x l -> exists y,In y k /\ R x y.
Proof.
 induction E as [|u v l k U V IH];simpl; [tauto|].
 intros [<-|I];[exists v;auto|]. destruct (IH I);firstorder.
Qed.
Lemma value_positive G H a (F:forall x,live G x -> exists y,bisim G H x y) :
 positive G a -> positive H a.
Proof.
 intros [x [X L]]. unfold incoming,Wiring.heads in X. apply in_flat_map in X.
 destruct X as [p [P T]]. destruct (F p P) as [q B].
 destruct (bisim_step B) as [_ [Q [_ A]]].
 destruct (related_arg A x T) as [y [Y R]]. exists y. split.
 - apply in_flat_map. exists q;auto.
 - now rewrite <- (proj1 (proj2 (proj2 (bisim_step R)))).
Qed.
Lemma share_face D E (S:indexed D E) : face D E.
Proof.
 destruct S as [[F B] [M Z]]. split;auto. split.
 - intro a. split;intros [x [X L]].
   + destruct (F _ X) as [y Y]. destruct (bisim_step Y) as [_ [V [R _]]];exists y;split;congruence.
   + destruct (B _ X) as [y Y]. destruct (bisim_step Y) as [V [_ [R _]]];exists y;split;congruence.
 - split.
   + intro a. split; apply value_positive;auto. intros x X. destruct (B _ X);eauto using bisim_sym.
   + intros x y I a. rewrite (proj1 (proj2 (proj2 (bisim_step (Z _ _ I)))));tauto.
Qed.

Lemma head_formula G W (O:graph_ok G) (T:Wiring.legal G W) :
 Wiring.heads (output G W)=map (resolve G W) (Wiring.heads G).
Proof.
 unfold Wiring.heads,output,Wiring.wired; simpl.
 generalize (Wiring.names G) as l. intro l. induction l as [|x l IH]; simpl;auto.
 unfold Wiring.keep at 1. destruct (W x) as [v|] eqn:E.
 - destruct (T x v E) as [L [[a Q] _]]. pose proof (leaf O _ L Q) as R;unfold args in R;rewrite R;auto.
 - simpl. rewrite map_app,IH;reflexivity.
Qed.
Lemma pred_change G W (g:graph_ok G) (w:Wiring.valid G W) x (L:live (output G W) x) :
 incoming (output G W) x <-> incoming G x \/ roots (output G W) x < roots G x.
Proof.
 apply output_live in L. destruct L as [X K]. apply keep_iff in K.
 assert (E:Wiring.pred (output G W) x=Wiring.pred G x + Wiring.load G W x).
 { unfold Wiring.pred. rewrite (head_formula g (Wiring.typed (proj1 w))).
   rewrite Wiring.count_filter,Wiring.count_direct. apply Wiring.partition_count; intro y.
   - rewrite !Nat.eqb_eq, (Wiring.anc_iff x y (proj1 w)).
     split; [intro Z;rewrite <-Z;apply Wiring.resolves|].
     intros H;apply Wiring.terminal_unique;auto. apply w.
   - rewrite Nat.eqb_eq,(Wiring.anc_iff x y (proj1 w)). intros ->. apply (Wiring.free (proj1 w)). }
 unfold incoming. rewrite !(count_occ_In Nat.eq_dec).
 pose proof (proj2 w x). unfold Wiring.pred in E.
 change (0<count_occ Nat.eq_dec (Wiring.heads (output G W)) x <->
    0<count_occ Nat.eq_dec (Wiring.heads G) x \/ roots G x-Wiring.load G W x<roots G x).
 unfold roots,charge,Wiring.capacity in *;simpl in *;lia.
Qed.

Lemma split_positive D C G (s:beside D C G) (d:graph_ok D) (c:graph_ok C) a :
 positive G a <-> positive D a \/ positive C a.
Proof.
 unfold positive,incoming,Wiring.heads.
 split.
 - intros [x [X L]]. apply in_flat_map in X. destruct X as [p [P I]].
   destruct (part_cases s p P) as [U|U].
   + left. pose proof (proj2 (proj2 (proj1 (proj2 s) _ U))) as A.
     rewrite map_id in A. change (In x (args G p)) in I. rewrite <- A in I.
     exists x;split;[apply in_flat_map;exists p;auto|].
     rewrite <- (proj2 (part_left s x (closed_args d p x U I)));auto.
   + right. pose proof (proj2 (proj2 (proj2 (proj2 s) _ U))) as A.
     rewrite map_id in A. change (In x (args G p)) in I. rewrite <- A in I.
     exists x;split;[apply in_flat_map;exists p;auto|].
     rewrite <- (proj2 (part_right s x (closed_args c p x U I)));auto.
 - intros [[x [X L]]|[x [X L]]];apply in_flat_map in X;destruct X as [p [P I]];exists x.
   + split; [apply in_flat_map;exists p;split;[exact (proj1 (part_left s p P))|]|].
     * pose proof (proj2 (proj2 (proj1 (proj2 s) _ P))) as A.
       rewrite map_id in A. change (In x (args G p));rewrite <- A;auto.
     * rewrite (proj2 (part_left s x (closed_args d p x P I)));auto.
   + split; [apply in_flat_map;exists p;split;[exact (proj1 (part_right s p P))|]|].
     * pose proof (proj2 (proj2 (proj2 (proj2 s) _ P))) as A.
       rewrite map_id in A. change (In x (args G p));rewrite <- A;auto.
     * rewrite (proj2 (part_right s x (closed_args c p x P I)));auto.
Qed.
Definition corr (D E:named) C x y := mates D E x y \/ (live C x /\ x=y).
Lemma corr_flip D E C x y : corr D E C x y -> corr E D C y x.
Proof. intros [M|[K ->]];[left;now apply mate_rev|right;auto]. Qed.
Lemma separate D C G (s:beside D C G) (g:graph_ok G) x :
 live D x -> live C x -> False.
Proof.
 pose proof (Permutation_NoDup (Permutation_sym (proj1 s)) (once g)) as T.
 rewrite map_id in T. intros X Y. unfold live in X,Y.
 apply in_split in X. destruct X as [l [r R]].
 rewrite R,<-app_assoc in T. simpl in T.
 apply (NoDup_remove_2 _ _ _ T). apply in_or_app. right;apply in_or_app;auto.
Qed.
Lemma corr_fun (D E:named) C G (s:beside D C G) (g:graph_ok G) x y z :
 corr D E C x y -> corr D E C x z -> y=z.
Proof.
 intros [M|[X A]] [N|[Y B]].
 - eapply mate_unique;eauto.
 - contradiction (separate s g x (proj1 (proj1 M)) Y).
 - contradiction (separate s g x (proj1 (proj1 N)) X).
 - congruence.
Qed.

Section Transfer.
Context {D E P Q:named} {C G H:graph} {W V:board}.
Hypotheses (f:face D E) (c:graph_ok C) (b:board_ok D C G W) (b':board_ok E C H V)
 (K:forall x y a,live D x -> live E y -> label D x=inr a -> label E y=inr a ->
         keep W x=keep V y)
 (J:forall x,live C x -> keep W x=keep V x)
 (O:graph_of P=output G W) (O':graph_of Q=output H V)
 (Z:aligned P Q) (R:forall x y, mates P Q x y -> corr D E C x y).
Let s := proj1 b.
Let t := proj1 b'.
Lemma summed_var x a : live G x -> label G x=inr a ->
 exists y, live H y /\ label H y=inr a /\ keep W x=keep V y.
Proof.
 intros X L. destruct (part_cases s x X) as [U|U].
 - rewrite (proj2 (part_left s x U)) in L.
   destruct (proj1 (proj1 (proj2 f) a) (ex_intro _ x (conj U L))) as [y [Y F]].
   exists y. destruct (part_left t y Y) as [Y' E']. split;auto. split;[congruence|].
   exact (K x y U Y L F).
 - exists x. destruct (part_right t x U) as [Y F]. split;auto. split;auto.
   rewrite F,<- (proj2 (part_right s x U));auto.
Qed.
Lemma sum_root x a : rooted G x -> label G x=inr a ->
 exists y, corr D E C x y /\ live H y /\ label H y=inr a /\ roots G x=roots H y.
Proof.
 intros [X I] L. destruct (part_cases s x X) as [U|U].
 - destruct (proj1 (proj2 s) x U) as [L1 [I1 _]].
   assert (rx:rooted D x) by (split;auto;rewrite I1;auto). destruct (proj1 (proj1 f) x rx) as [y M].
   pose proof (proj1 (proj1 (proj2 M))) as Y.
   destruct (proj1 (proj2 t) y Y) as [L2 [I2 _]].
   exists y. split; [left;auto|]. split;[exact (proj1 (part_left t y Y))|].
   split;[rewrite <-L2,<- (proj2 (proj2 (proj2 f)) x y M a);congruence|].
   rewrite <-I1,<-I2. exact (proj2 (proj2 (proj2 M))).
 - destruct (proj2 (proj2 s) x U) as [L1 [I1 _]].
   destruct (proj2 (proj2 t) x U) as [L2 [I2 _]].
   exists x. split; [right;auto|]. split; [exact (proj1 (part_right t x U))|].
   split;congruence.
Qed.
Lemma var_forward a : occurs P a -> occurs Q a.
Proof.
 rewrite O,O'. intros [x [X L]]. apply output_live in X.
 destruct (@summed_var x a (proj1 X) L) as [y [Y [A B]]].
 exists y. split;[|exact A]. apply output_live;split;[exact Y|rewrite <-B;exact (proj2 X)].
Qed.
Lemma lost_forward x y : corr D E C x y -> roots G x=roots H y ->
 live Q y -> roots P x < roots G x -> roots Q y < roots H y.
Proof.
 intros M I L U. destruct (Nat.eq_dec (roots Q y) 0) as [A|A];[lia|].
 assert (Y:rooted Q y) by (split;auto;lia).
 destruct (proj2 Z y Y) as [z N].
 assert (E1:x=z).
 { eapply (corr_fun t (proj1 (proj2 b')));apply corr_flip; [exact M|apply R;auto]. }
 subst z. pose proof (proj2 (proj2 (proj2 N))). lia.
Qed.
Lemma positive_forward a : positive P a -> positive Q a.
Proof.
 intros [x [I L]]. pose proof (incoming_live (well P) x I) as X.
 rewrite O in X,I,L. change (label G x=inr a) in L.
 pose proof (proj1 (proj2 b)) as G0. pose proof (proj1 (proj2 (proj2 b))) as GW.
 pose proof (proj1 (proj2 b')) as H0. pose proof (proj1 (proj2 (proj2 b'))) as HV.
 destruct (output_live G W x) as [F _]. destruct (F X) as [U Kx].
 destruct (summed_var x U L) as [z [B [T Jz]]].
 assert (Keep:forall y,live H y -> label H y=inr a -> live (output H V) y).
 { intros y Y A. apply output_live;split;auto.
   rewrite <- (proj1 (proj1 (proj2 (proj2 (proj2 b')))) z y B Y ltac:(congruence)), <- Jz;auto. }
 destruct (proj1 (pred_change G0 GW x X) I) as [P0|P0].
 - assert (S:positive H a).
   { rewrite (split_positive t (well E) c),<- (proj1 (proj2 (proj2 f)) a),
       <- (split_positive s (well D) c). exists x;auto. }
   destruct S as [y [Y A]]. exists y. rewrite O'. split;auto.
   apply (pred_change H0 HV y (Keep y (incoming_live H0 y Y) A));auto.
 - assert (X0:rooted G x) by (split;auto;lia).
   destruct (@sum_root x a X0 L) as [y [M [Y [A B']]]].
   exists y. rewrite O'. split;auto.
   apply (pred_change H0 HV y (Keep y Y A)). right.
   rewrite <- O'. apply (@lost_forward x y M B');[rewrite O';apply Keep;auto|rewrite O;auto].
Qed.
Lemma rooted_forward x y : mates P Q x y -> forall a,label P x=inr a -> label Q y=inr a.
Proof.
 intros M a. rewrite O,O'. change (label G x=inr a -> label H y=inr a).
 destruct (@R x y M) as [N|[U ->]].
 - rewrite (proj2 (part_left s x (proj1 (proj1 N)))),
           (proj2 (part_left t y (proj1 (proj1 (proj2 N))))).
   apply (proj2 (proj2 (proj2 f)) x y N a).
 - rewrite (proj2 (part_right s y U)),(proj2 (part_right t y U));auto.
Qed.
End Transfer.
Theorem interface_products D E P Q : face D E -> plug D E P Q -> face P Q.
Proof.
 intros F [C [G [H [W [V [eta A]]]]]].
 destruct A as [c B B' _ _ [K J] U T L R].
 assert (K1:forall x y a,live D x -> live E y -> label D x=inr a -> label E y=inr a ->
         keep W x=keep V y).
 { intros x y a X Y X1 Y1. specialize (K x y a X Y X1 Y1).
   unfold keep,Wiring.keep. destruct (W x),(V y);simpl in *;tauto. }
 assert (J1:forall x, live C x -> keep W x=keep V x).
 { intros x X. unfold keep,Wiring.keep. rewrite J;auto. destruct (W x);auto. }
 assert (K2:forall x y a,live E x -> live D y -> label E x=inr a -> label D y=inr a ->
         keep V x=keep W y) by (intros;symmetry;eauto).
 assert (J2:forall x, live C x -> keep V x=keep W x) by (intros;symmetry;auto).
 assert (R2:forall x y,mates Q P x y -> corr E D C x y).
 { intros x y M. apply corr_flip. apply R;now apply mate_rev. }
 assert (L2:aligned Q P).
 { destruct L as [L L']. split;intros;[destruct (L' _ H0)|destruct (L _ H0)];eauto using mate_rev. }
 split;[auto|]. split.
 - intro a. split; [exact (var_forward F B B' K1 J1 U T (a:=a))|
                    exact (var_forward (face_rev F) B' B K2 J2 T U (a:=a))].
 - split.
   + intro a. split;[exact (positive_forward F c B B' K1 J1 U T L R (a:=a))|
                     exact (positive_forward (face_rev F) c B' B K2 J2 T U L2 R2 (a:=a))].
   + intros x y M a. split.
     * exact (rooted_forward F B B' U T R M (a:=a)).
     * exact (rooted_forward (face_rev F) B' B T U R2 (mate_rev M) (a:=a)).
Qed.
