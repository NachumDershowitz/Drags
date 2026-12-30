(* Context successors use their actual left wire terminal. A bound
   input label chooses the terminal of one occurrence. Varying the
   preferred occurrence suffices for support, without enumerating the
   Cartesian product of all possible choices. *)
From Coq Require Import List Arith Lia Bool.
Require Import Sharing Indexed Interface RootMaps Frames Single InnerDrawing InnerChain.
Set Implicit Arguments.
Definition accept D a v := if tag_eq (label D v) (inr a) then true else false.
Definition pick D i a :=
 let usual:=match find (accept D a) (verts D) with Some x=>x | None=>0 end in
 if in_dec Nat.eq_dec i (verts D) then
   if tag_eq (label D i) (inr a) then i else usual
 else usual.
Lemma accept_eq D a v : accept D a v=true <-> label D v=inr a.
Proof. unfold accept. destruct tag_eq;intuition discriminate. Qed.
Lemma pick_any D i a : occurs D a -> live D (pick D i a) /\ label D (pick D i a)=inr a.
Proof.
 intros [x [X A]]. unfold pick. destruct (find (accept D a) (verts D)) eqn:E.
 - apply find_some in E;destruct E as [T U]. apply accept_eq in U.
   destruct in_dec;[destruct tag_eq|];split;auto.
 - pose proof (find_none _ _ E _ X) as J. apply accept_eq in A;congruence.
Qed.
Lemma preferred D i a : live D i -> label D i=inr a -> pick D i a=i.
Proof.
 intros X Y. unfold pick. destruct in_dec;[destruct tag_eq;congruence|contradiction].
Qed.
Definition bound_label D W a := negb (keep W (pick D 0 a)).
Definition serial (D P:named) C n :=
 if in_dec Nat.eq_dec n (map (name P) (support P)) then
   Some (address_of D C (seek P n), roots P (seek P n))
 else None.
Lemma serial_in (D P:named) C x : rooted P x ->
 serial D P C (name P x)=Some (address_of D C x,roots P x).
Proof.
 intro X;unfold serial. destruct in_dec;[rewrite lookup;auto|].
 exfalso. apply n,in_map,support_ok;auto.
Qed.
Lemma serial_out (D P:named) C n a k : serial D P C n=Some (a,k) ->
 exists x,rooted P x /\ name P x=n /\ roots P x=k /\ address_of D C x=a.
Proof.
 unfold serial. destruct in_dec;[|discriminate]. apply in_map_iff in i.
 destruct i as [x [<- X]]. apply support_ok in X. rewrite lookup;auto.
 intro K. inversion K. exists x. auto.
Qed.
Definition cap D := S (fold_right Nat.max 0 (verts D)).
Lemma cap_ok D x : live D x -> x<cap D.
Proof.
 unfold live,cap. generalize (verts D). intros l. induction l as [|v l IH];simpl;[tauto|].
 intros [<-|X];[lia|specialize (IH X);lia].
Qed.
Definition dest (D:named) C G W x := address_of D C (resolve G W x).
Definition choices (D P:named) C G W : plan :=
 @Build_plan (cap D) (Nat.lt_0_succ _)
 (bound_label D W) (fun _ z=>live C z /\ keep W z=true)
 (fun _ z=>label C z) (fun _ z=>map (dest D C G W) (args C z))
 (fun i a=>dest D C G W (pick D i a)) (serial D P C).

Lemma keep_internal D C G W (B:board_ok D C G W) x a (X:live D x) (A:label D x=inl a) :
 keep W x=true.
Proof.
 apply keep_iff. destruct (W x) as [v|] eqn:Y;auto.
 destruct (Wiring.typed (proj1 (proj1 (proj2 (proj2 B)))) x Y) as [_ [[b T] _]].
 change (label G x=inr b) in T. rewrite (proj2 (part_left (proj1 B) x X)) in T;congruence.
Qed.

Section Products.
Context {D E P Q:named} {C G H:graph} {W V:board} {eta:nat->nat}.
Variable A:extension D E P Q C G H W V eta.
Variable F:face D E.
Let L:=first_ok A.
Let R:=second_ok A.
Let LS:=proj1 L.
Let RS:=proj1 R.
Let LW:=proj1 (proj1 (proj2 (proj2 L))).
Let f:=choices D P C G W.
Lemma register_pair x y (M:mates P Q x y) :
 address_of D C x=address_of E C y.
Proof.
 destruct (inherited A M) as [J|[U ->]];unfold address_of.
 - destruct (in_dec Nat.eq_dec x (verts C)) as [X|X].
   + exfalso. exact (separate LS (proj1 (proj2 L)) x (proj1 (proj1 J)) X).
   + destruct (in_dec Nat.eq_dec y (verts C)) as [Y|Y].
     * exfalso. exact (separate RS (proj1 (proj2 R)) y (proj1 (proj1 (proj2 J))) Y).
     * rewrite (proj1 (proj2 (proj2 J)));auto.
 - destruct in_dec;[auto|contradiction].
Qed.
Lemma pick_kept x a i : live D x -> label D x=inr a -> keep W x=keep W (pick D i a).
Proof.
 intros X T. destruct (@pick_any D i a (ex_intro _ x (conj X T))) as [Y U].
 destruct (part_left LS _ X) as [X1 T1]. destruct (part_left LS _ Y) as [Y1 U1].
 exact (proj1 (proj1 (proj2 (proj2 (proj2 L)))) _ _ X1 Y1 ltac:(congruence)).
Qed.
Lemma bound_iff x a : live D x -> label D x=inr a ->
 (bound_label D W a=true <-> keep W x=false).
Proof. intros X T. unfold bound_label. rewrite negb_true_iff. now rewrite (@pick_kept x a 0 X T). Qed.
Lemma first_mask i x : live D x -> retained (single f i) (label D x)=keep W x.
Proof.
 intro X. destruct (label D x) as [a|a] eqn:T.
 - symmetry. eapply keep_internal; eauto.
 - change (negb (bound_label D W a)=keep W x). unfold bound_label.
   rewrite negb_involutive. symmetry. exact (@pick_kept x a 0 X T).
Qed.
Lemma other_mask i y : live E y -> retained (single f i) (label E y)=keep V y.
Proof.
 intro Y. destruct (label E y) as [a|a] eqn:T.
 - symmetry. eapply keep_internal; eauto.
 - destruct (proj2 (proj1 (proj2 F) a) (ex_intro _ y (conj Y T))) as [x [X U]].
   rewrite <- (@match_keep D E P Q C G H W V eta A x y a X Y U T),<-U.
   apply first_mask;auto.
Qed.
Lemma here_landing x (X:live C x) :
 right_place D C W P (resolve G W x) (dest D C G W x).
Proof.
 exists (resolve G W x). split;[exact (proj1 (context_chain A F x X))|].
 apply bisim_refl;[apply well|rewrite (out1 A)].
 exact (Wiring.rho_in x LW (proj1 (part_right LS x X))).
Qed.
Lemma here_input i x a (X:live D x) (T:label D x=inr a)
 (B:bound_label D W a=true) :
 right_place D C W P (resolve G W x) (dest D C G W (pick D i a)).
Proof.
 pose proof (ex_intro (fun x=>live D x /\ label D x=inr a) x (conj X T)) as U.
 destruct (@pick_any D i a U) as [Y K].
 destruct (proj1 (proj1 (proj2 F) a) U) as [z [Z M]].
 pose proof (proj1 (@bound_iff x a X T) B) as B1.
 pose proof (proj1 (@bound_iff _ a Y K) B) as B2.
 exists (resolve G W (pick D i a)). split.
 - exact (proj1 (@binding_chain D E P Q C G H W V eta A F _ _ _ Y Z K M B2)).
 - rewrite (out1 A). apply (proj2 (proj1 (proj2 (proj2 (proj2 L)))));auto.
   + exact (proj1 (part_left LS _ X)).
   + exact (proj1 (part_left LS _ Y)).
   + rewrite (proj2 (part_left LS _ X)),(proj2 (part_left LS _ Y));congruence.
Qed.
Lemma other_input i y a (Y:live E y) (T:label E y=inr a)
 (B:bound_label D W a=true) :
 right_place E C V Q (resolve H V y) (dest D C G W (pick D i a)).
Proof.
 pose proof (proj2 (proj1 (proj2 F) a) (ex_intro _ y (conj Y T))) as U.
 destruct (@pick_any D i a U) as [X K].
 pose proof (proj1 (@bound_iff _ _ X K) B) as B1.
 exact (proj2 (@binding_chain D E P Q C G H W V eta A F _ _ _ X Y K T B1)).
Qed.
Lemma depicts_here i : depicts (single f i) D P C G W (dest D C G W).
Proof.
 constructor.
 - reflexivity.
 - exact L.
 - exact (out1 A).
 - exact (first_mask i).
 - intro;reflexivity.
 - reflexivity.
 - reflexivity.
 - exact here_landing.
 - exact (here_input i).
 - intros x X. exists (address_of D C x). split.
   + exact (@serial_in D P C x X).
   + exact (@rooted_place D P C G W L (out1 A) x X).
 - intros n a k J. destruct (@serial_out D P C n a k J) as [x [X [U [K <-]]]].
   exists x. split;[exact (@rooted_place D P C G W L (out1 A) x X)|auto].
Qed.
Lemma depicts_other i : depicts (single f i) E Q C H V (dest D C G W).
Proof.
 constructor.
 - reflexivity.
 - exact R.
 - exact (out2 A).
 - exact (other_mask i).
 - intros x. change (live C x /\ keep W x=true <-> live C x /\ keep V x=true).
   split;intros [X K];split;auto;[rewrite <- (context_keep A _ X)|rewrite (context_keep A _ X)];auto.
 - reflexivity.
 - reflexivity.
 - intros x X. exact (proj2 (context_chain A F x X)).
 - exact (other_input i).
 - intros y Y. exists (address_of E C y). split.
   + destruct (proj2 (residual A) _ Y) as [x X].
     rewrite <- (register_pair X),<- (proj1 (proj2 (proj2 X))),<- (proj2 (proj2 (proj2 X))).
     exact (@serial_in D P C x (proj1 X)).
   + exact (@rooted_place E Q C H V R (out2 A) y Y).
 - intros n a k J. destruct (@serial_out D P C n a k J) as [x [X [U [K <-]]]].
   destruct (proj1 (residual A) _ X) as [y M]. pose proof (proj1 (proj2 M)) as Y.
   exists y. split.
   + rewrite (register_pair M). exact (@rooted_place E Q C H V R (out2 A) y Y).
   + destruct M as [_ [_ [N T]]];split;[auto|split;congruence].
Qed.

Lemma point_input x (X:live D x) : address_of D C x=inl (name D x).
Proof.
 unfold address_of. destruct in_dec;auto. exfalso. exact (separate LS (proj1 (proj2 L)) x X i).
Qed.
Lemma input_hit x y (X:live D x) (N:W x=None) (Y:live D y)
 (I:incoming D y) (T:Wiring.reaches W y x) : witness_at f D (name D x).
Proof.
 exists y;split;[exact (cap_ok D _ Y)|].
 destruct (Wiring.split_reach T) as [z [J U]].
 destruct (Wiring.typed LW y J) as [_ [[a K] _]].
 change (label G y=inr a) in K. rewrite (proj2 (part_left LS _ Y)) in K.
 right;exists a. split.
 - apply (proj2 (@bound_iff y a Y K)), Wiring.keep_iff. exists z;auto.
 - split;[exists y;auto|].
   change (address_of D C (Wiring.rho G W (pick D y a))=inl (name D x)).
   rewrite (@preferred D y a Y K), (@Wiring.terminal_unique G W y x LW (or_intror T) N).
   exact (point_input x X).
Qed.
Lemma external_hit x y z (X:live D x) (N:W x=None) (Z:live C z)
 (I:In y (args C z)) (T:Wiring.reaches W y x) : witness_at f D (name D x).
Proof.
 exists 0;split;[apply nonempty|]. left. exists z. split.
 - split;auto. apply keep_iff. destruct (W z) as [u|] eqn:B;auto.
   destruct (Wiring.typed LW z B) as [_ [[a K] _]].
   change (label G z=inr a) in K. rewrite (proj2 (part_right LS _ Z)) in K.
   rewrite (leaf (ctx_ok A) z Z K) in I;contradiction.
 - apply in_map_iff. exists y. split;auto.
   change (address_of D C (Wiring.rho G W y)=inl (name D x)).
   rewrite (@Wiring.terminal_unique G W y x LW (or_intror T) N). exact (point_input x X).
Qed.
Lemma lost_hit x (X:live D x) (N:W x=None) :
 roots P x<roots D x -> witness_at f D (name D x).
Proof.
 intro J. rewrite (out1 A),(proj1 (proj2 (proj1 (proj2 LS) x X))) in J.
 change (roots G x-Wiring.load G W x<roots G x) in J.
 unfold Wiring.load in J. destruct (filter _ _) as [|y k] eqn:Y;[simpl in J;lia|].
 assert (I:In y (filter (Wiring.anc G W x) (Wiring.heads G))) by (rewrite Y;simpl;auto).
 apply filter_In in I. destruct I as [I T]. apply (Wiring.anc_iff _ _ LW) in T.
 apply in_flat_map in I; destruct I as [z [Z U]].
 change (In y (args G z)) in U.
 destruct (part_cases LS z Z) as [Z1|Z1].
 - pose proof (proj2 (proj2 (proj1 (proj2 LS) z Z1))) as R0. rewrite map_id in R0.
   rewrite <- R0 in U. apply (@input_hit x y X N (closed_args (well D) _ _ Z1 U));auto.
   apply in_flat_map;exists z;auto.
 - pose proof (proj2 (proj2 (proj2 (proj2 LS) z Z1))) as R0. rewrite map_id in R0.
   rewrite <- R0 in U. exact (@external_hit x y z X N Z1 U T).
Qed.
Theorem choices_supported : supported f D.
Proof.
 intros x X K. pose proof (proj1 X) as X1.
 assert (N:keep W x=true).
 { rewrite <- (first_mask 0 x X1);exact K. }
 pose proof (@product_budget D P C G W L (out1 A) x X1) as J.
 destruct (Nat.eq_dec (roots P x) (roots D x)) as [U|U].
 - left;exists (name P x).
   assert (T:rooted P x).
   { split;[rewrite (out1 A);apply output_live;split;auto;exact (proj1 (part_left LS x X1))|
     rewrite U;exact (proj2 X)]. }
   rewrite <- U,<- (point_input x X1). exact (@serial_in D P C x T).
 - right;apply (@lost_hit x X1);[now apply keep_iff|lia].
Qed.
End Products.
Theorem inner D E P Q : face D E -> plug D E P Q ->
 exists f,(exists out:nat->list nat,forall i z,i<count f -> (outside f i z <-> In z (out i))) /\
   supported f D /\ forall i,i<count f ->
   exists U V, drawn (single f i) D U /\ drawn (single f i) E V /\ indexed P U /\ indexed Q V.
Proof.
 intros F [C [G [H [W [V [eta A]]]]]].
 exists (choices D P C G W). split.
 - exists (fun _=>filter (keep W) (verts C)).
   intros i z I. rewrite filter_In. reflexivity.
 - split;[exact (choices_supported A)|]. intros i I.
   destruct (depict_drawn (depicts_here A F i) (ctx_ok A)) as [U [X Z]].
   destruct (depict_drawn (depicts_other A F i) (ctx_ok A)) as [T [Y K]].
   exists U,T;auto.
Qed.
