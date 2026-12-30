(* A composite block and the corresponding outer block on a single
   inner choice have the same pointed values. A separate inner choice
   can be used for each block. *)
From Coq Require Import List Arith Bool Lia.
Require Import Sharing Indexed RootMaps Interface Frames Single Draw Stack.
Set Implicit Arguments.

Lemma addr_lift D a : addr D (lift1 a)=lift1 (addr D a).
Proof. destruct a;reflexivity. Qed.
Lemma paired_map {X Y Z:Type} (R:Y->Z->Prop) (h:X->Y) (k:X->Z) l :
 (forall x,In x l -> R (h x) (k x)) -> Forall2 R (map h l) (map k l).
Proof. induction l as [|x l IH];intro H;simpl;constructor;[apply H;simpl;auto|].
 apply IH;intros;apply H;simpl;auto.
Qed.
Lemma paired_bimap {X Y:Type} (R:X->Y->Prop) (S:relation) (h:X->nat) (k:Y->nat) l m :
 (forall x y,R x y -> S (h x) (k y)) -> Forall2 R l m -> Forall2 S (map h l) (map k m).
Proof. intros H P. induction P;simpl;constructor;auto. Qed.

Section Block.
Context {f g:plan} {L:nat->option nat} {D U T Y:named} {c b d:chart} {k:nat}.
Let i:=row f k.
Let j:=col f k.
Let h:=stack f g L.
Variable Lab:labels D L.
Variable K:k<total f g.
Variable C:local_draw f D i U c.
Variable B:renders g U T b.
Variable Z:renders h D Y d.
Let J:=proj2 (@indices f g k K).

Inductive projects : address -> address -> Prop :=
 | earlier u : node f D i u -> retained g (atnode f D i u)=true ->
      projects (inl (place c 0 u)) (lift1 u)
 | later z : outside g j z -> projects (inr z) (inr (new z)).

Lemma pair_nodes v w (M:projects v w) :
 node g U j v /\ node h D k w /\ atnode g U j v=atnode h D k w.
Proof.
 destruct M as [u N R|z X].
 - split.
   + destruct (local_node C u N) as [E [A _]]. simpl. rewrite A;auto.
   + destruct u as [x|z].
     * destruct N as [N Kx]. split;[|exact (proj1 (proj2 (local_node C (inl x) (conj N Kx))))].
       split;[exact N|]. unfold h. rewrite retained_both,Kx. exact R.
     * change (extpred f g i j (old z) /\ label U (place c 0 (inr z))=extmark f g i j (old z)).
       unfold extpred,extmark;rewrite even_l. split;[exact (conj N R)|].
       exact (proj1 (proj2 (local_node C (inr z) N))).
 - change (outside g j z /\ extpred f g i j (new z) /\ mark g j z=extmark f g i j (new z)).
   unfold extpred,extmark;rewrite odd_r;auto.
Qed.
Lemma original_label x (N:node f D i (inl x)) : label U (copy c 0 x)=label D x.
Proof. exact (proj1 (proj2 (local_node C (inl x) N))). Qed.
Lemma lifted_endpoint a (V:valid_address g U j a) :
 projects (addr U a) (addr D (lift2 f a)).
Proof.
 destruct a as [n|z];[|apply later;auto].
 destruct V as [x [X [<- A]]]. destruct (local_root C X) as [_ [E Y0]].
 pose proof (point f _ _ _ E) as N.
 change (projects (inl (seek U (name U x))) (addr D (lift1 (slot f (name U x))))).
 rewrite (lookup _ X),addr_lift. rewrite <- Y0 at 1.
 apply earlier;auto. rewrite <- (proj1 (proj2 (local_node C _ N))),Y0;auto.
Qed.
Lemma reroute_edge a (M:pointed_at f D i a) :
 projects (follow g U j (place c 0 (addr D a))) (addr D (reroute f g L i j a)).
Proof.
 destruct (incident C M) as [V X]. pose proof (point f _ _ _ V) as N.
 pose proof (proj1 (proj2 (local_node C _ N))) as A.
 unfold reroute,follow. rewrite (label_at f i a Lab V),<-A.
 destruct (label U (place c 0 (addr D a))) as [p|p] eqn:E.
 - cbn [tag]. rewrite addr_lift. apply earlier;auto. rewrite <- A;auto.
 - cbn [tag]. destruct (remove_label g p) eqn:F.
   + apply lifted_endpoint. apply (used B);auto. exists (place c 0 (addr D a));auto.
   + rewrite addr_lift. apply earlier;auto. rewrite <-A. simpl;rewrite F;auto.
Qed.
Lemma direct_edge x (X:live D x) (Y0:incoming D x) :
 projects (follow g U j (place c 0 (follow f D i x))) (follow h D k x).
Proof.
 unfold follow at 2 3. destruct (label D x) as [a|a] eqn:H.
 - assert (N:node f D i (inl x)) by (simpl;rewrite H;auto).
   unfold follow. rewrite (proj1 (proj2 (local_node C _ N))). cbn [atnode]. rewrite H. apply (earlier (inl x));auto. simpl;rewrite H;auto.
 - change (projects (follow g U j (place c 0
       (if remove_label f a then addr D (redirect f i a) else inl x)))
       (if remove_label f a || remove_label g a then addr D (redir f g L i j a) else inl x)).
   unfold redir. destruct (remove_label f a) eqn:M.
   + apply reroute_edge. right;exists a. split;auto. split;auto. exists x;auto.
   + assert (N:node f D i (inl x)) by (simpl;rewrite H;simpl;rewrite M;auto).
     unfold follow. rewrite (proj1 (proj2 (local_node C _ N))).
     cbn [atnode orb]. rewrite H. destruct (remove_label g a) eqn:K0.
     * apply lifted_endpoint. apply (used B);auto. apply (pos_direct C).
       split;auto. exists x;auto.
     * apply (earlier (inl x));auto. simpl;rewrite H;simpl;rewrite K0;auto.
Qed.
Lemma paired_edges v w (M:projects v w) :
 Forall2 projects (edges g U j v) (edges h D k w).
Proof.
 destruct M as [u N R|z X].
 - change (Forall2 projects (map (follow g U j) (args U (place c 0 u))) (edges h D k (lift1 u))).
   rewrite (proj2 (proj2 (local_node C u N))),map_map.
   destruct u as [x|z].
   + cbn [edges lift1]. rewrite map_map. apply paired_map. intros y Y0.
     apply direct_edge;[exact (closed_args (well D) _ _ (proj1 N) Y0)|].
     exact (on_arg _ _ _ (proj1 N) Y0).
   + cbn [edges lift1 h stack successors]. unfold extsucc. rewrite even_l.
     rewrite !map_map. apply paired_map. intros a Y0.
     apply reroute_edge. left;exists z;auto.
 - cbn [edges h stack successors]. unfold extsucc. rewrite odd_r.
   rewrite map_map. apply paired_map. intros a Y0.
   apply lifted_endpoint. exact (proj2 (proj2 (proj2 (outside_data B z J X))) _ Y0).
Qed.

Definition block_pairs x y := exists v w,projects v w /\ place b j v=x /\ place d k w=y.
Lemma block_sim : simulation T Y block_pairs.
Proof.
 intros x y [v [w [M [<- <-]]]].
 destruct (pair_nodes M) as [V [W E]].
 destruct (@read_node g U T b j v B J V) as [X [H R]].
 destruct (@read_node h D Y d k w Z K W) as [Y0 [H' R']].
 split;auto. split;auto. split;[congruence|].
 rewrite R,R'. eapply paired_bimap;[|exact (paired_edges M)].
 intros a z T0. exists a,z;auto.
Qed.
Lemma block_value v w (M:projects v w) : bisim T Y (place b j v) (place d k w).
Proof.
 exists block_pairs;split;[exact block_sim|]. exists v,w;auto.
Qed.
Lemma block_fwd v (V:node g U j v) : exists y,bisim T Y (place b j v) y.
Proof.
 destruct v as [x|z].
 - destruct V as [X H]. destruct (local_all C x X) as [u [N <-]].
   rewrite (proj1 (proj2 (local_node C u N))) in H.
   eexists;apply block_value;exact (earlier u N H).
 - eexists;apply block_value;exact (later z V).
Qed.
Lemma block_rev w (W:node h D k w) : exists x,bisim T Y x (place d k w).
Proof.
 destruct w as [x|z].
 - destruct W as [X H]. unfold h in H. rewrite retained_both,andb_true_iff in H.
   destruct H as [A R]. eexists;apply block_value;exact (earlier (inl x) (conj X A) R).
 - change (extpred f g i j z) in W. unfold extpred in W.
   pose proof (classify z) as E. destruct (unpack z) as [r|s];subst z.
   + destruct W as [N R]. eexists;apply block_value;exact (earlier (inr r) N R).
   + eexists;apply block_value;exact (later s W).
Qed.
Lemma block_addr a (V:valid_address g U j a) :
 bisim T Y (locate b j a) (locate d k (lift2 f a)).
Proof.
 rewrite (@location g U T b j a B V).
 rewrite (@location h D Y d k (lift2 f a) Z
    (@lift2_ok f g L D k i j U c a eq_refl eq_refl C V Lab)).
 apply block_value;apply lifted_endpoint;auto.
Qed.
End Block.

Section Projection.
Context {f g:plan} {L:nat->option nat} {D P X Y:named} {a d:chart}.
Variable Lab:labels D L.
Variable Fam:family_draw f D P.
Variable A:renders g P X a.
Variable Av:available g P.
Variable Z:renders (stack f g L) D Y d.
Lemma presentation i (I:i<count f) :
 exists U T c b,local_draw f D i U c /\ renders g U T b /\ indexed X T.
Proof.
 destruct (@Fam i I) as [U [[c [C _]] S]].
 destruct (@Av U (share_face S)) as [T [b [B _]]].
 exists U,T,c,b. split;auto. split;auto. exact (frames_preserve A B S).
Qed.
Lemma covers_outer x (X0:live X x) : exists y,bisim X Y x y.
Proof.
 destruct (presentation (i:=0) (nonempty f)) as [U [T [c [b [C [B S]]]]]].
 destruct (proj1 (proj1 S) _ X0) as [t H].
 destruct (all_nodes B t (proj1 (proj2 (bisim_step H)))) as [j [v [J [N <-]]]].
 destruct (@zip f g 0 j (nonempty f) J) as [k [K [R E]]].
 rewrite <-R in C.
 pose proof (@block_fwd f g L D U T Y c b d k Lab K C B Z v) as Q.
 rewrite E in Q. destruct (Q N) as [y T0]. exists y;eapply bisim_trans;eauto.
Qed.
Lemma covers_stack y (Y0:live Y y) : exists x,bisim X Y x y.
Proof.
 destruct (all_nodes Z y Y0) as [k [w [K [W <-]]]].
 destruct (presentation (proj1 (@indices f g k K))) as [U [T [c [b [C [B S]]]]]].
 destruct (@block_rev f g L D U T Y c b d k Lab K C B Z w W) as [t H].
 destruct (proj2 (proj1 S) _ (proj1 (bisim_step H))) as [x M].
 exists x;eapply bisim_trans;eauto.
Qed.
Lemma root_present x (X0:rooted X x) :
 exists y,mates X Y x y /\ bisim X Y x y.
Proof.
 destruct (presentation (i:=0) (nonempty f)) as [U [T [c [b [C [B S]]]]]].
 destruct (proj1 (proj1 (proj2 S)) _ X0) as [t M].
 destruct (root_out B (proj1 (proj2 M))) as [v [R T0]].
 assert (G:register (stack f g L) (name T t)=Some (lift2 f v,roots T t))
   by (cbn [register stack];rewrite R;auto).
 destruct (root_in Z _ G) as [_ [W [N W0]]].
 exists (locate d 0 (lift2 f v));split.
 - destruct M as [_ [_ [J H]]];unfold mates. split;auto. split;auto. split;congruence.
 - eapply bisim_trans;[exact (proj2 (proj2 S) x t M)|].
   rewrite <- (row0 f) in C.
   pose proof (@block_addr f g L D U T Y c b d 0 Lab (size f g) C B Z v) as V.
   rewrite col0 in V. specialize (V (proj1 (root_in B _ R))).
   now rewrite T0 in V.
Qed.
Lemma root_reflected y (Y0:rooted Y y) :
 exists x,mates X Y x y.
Proof.
 destruct (root_out Z Y0) as [v [R _]].
 cbn [register stack] in R. destruct (register g (name Y y)) as [[u n]|] eqn:H;[|discriminate].
 simpl in R. inversion R;subst n.
 destruct (root_in A _ H) as [_ [X0 [J N]]].
 exists (locate a 0 u). unfold mates;auto.
Qed.
End Projection.
Theorem stack_indexed f g L D P X Y : labels D L ->
 family_draw f D P -> drawn g P X -> drawn (stack f g L) D Y -> indexed X Y.
Proof.
 intros Lab Fam G [d [Z _]]. pose proof (plan_available (plan_sound G)) as Av.
 destruct G as [a [A _]].
 split.
 - split;[exact (covers_outer Lab Fam A Av Z)|exact (covers_stack Lab Fam A Av Z)].
 - split.
   + split.
     * intros x X0. destruct (root_present Lab Fam A Av Z X0) as [y [M _]];eauto.
     * exact (root_reflected A Z).
   + intros x y M. destruct (root_present Lab Fam A Av Z (proj1 M)) as [z [N V]].
     now rewrite (mate_unique M N).
Qed.
