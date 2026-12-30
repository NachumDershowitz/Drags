(* Renaming a finite board, including all intermediate capacities. *)
From Coq Require Import Arith List Lia Permutation.
Require Import Sharing QuotientBoard. Require RootMaps.
Set Implicit Arguments.
Section Rename.
Context {G H:graph} {f:nat->nat} {W:board}.
Hypotheses (g:graph_ok G) (h:graph_ok H) (F:equimorphism G H f) (w:Wiring.valid G W).
Definition rebased (H G:graph) (f:nat->nat) (W:board) : board :=
 fun y=> if in_dec Nat.eq_dec y (verts H)
         then option_map f (W (preimage (verts G) f y)) else None.
Let V:=rebased H G f W.
Lemma back x : live G x -> preimage (verts G) f (f x)=x.
Proof.
 apply preimage_at. eapply Permutation_NoDup;[apply Permutation_sym;exact (proj1 F)|apply (once h)].
Qed.
Lemma inj x y (X:live G x) (Y:live G y) : f x=f y -> x=y.
Proof. intro Z. rewrite <- (back x X), Z;apply back;auto. Qed.
Lemma image x : live G x -> live H (f x).
Proof. intro X; eapply Permutation_in; [exact (proj1 F)|apply in_map;auto]. Qed.
Lemma onto y : live H y -> exists x, live G x /\ f x=y.
Proof.
 intro Y. pose proof (Permutation_in _ (Permutation_sym (proj1 F)) Y) as K.
 apply in_map_iff in K. destruct K;firstorder.
Qed.
Lemma first x : live G x -> V (f x)=option_map f (W x).
Proof.
 intro X. unfold V,rebased. destruct (in_dec _ _ _);[now rewrite back|contradiction (n (image x X))].
Qed.
Lemma correspond x : live G x -> keep V (f x)=keep W x.
Proof. intro X. unfold keep,Wiring.keep. rewrite first;auto. now destruct (W x). Qed.
Lemma typed : Wiring.legal H V.
Proof.
 intros x y Z. assert (I:live H x).
 { unfold V,rebased in Z. destruct (in_dec _ _ _);[assumption|discriminate]. }
 destruct (onto x I) as [u [U <-]]. rewrite first in Z;auto.
 destruct (W u) as [v|] eqn:E;inversion Z.
 destruct (Wiring.typed (proj1 w) u E) as [_ [[a L] Y]]. split;auto. split.
 - exists a. change (label H (f u)=inr a). rewrite <- (proj1 (proj2 F u U));auto.
 - apply image;auto.
Qed.
Lemma lift x y : Wiring.reaches W x y -> Wiring.reaches V (f x) (f y).
Proof.
 induction 1 as [x y A|x y z A R IH].
 - constructor. rewrite first, A;auto. exact (proj1 (Wiring.typed (proj1 w) x A)).
 - eapply Wiring.hop;[|exact IH]. rewrite first,A;auto. exact (proj1 (Wiring.typed (proj1 w) x A)).
Qed.
Lemma lower u v : Wiring.reaches V u v -> forall x,live G x -> u=f x ->
 exists y, live G y /\ v=f y /\ Wiring.reaches W x y.
Proof.
 induction 1 as [u v Z|u t v Z A IH];intros x X ->;
 rewrite first in Z;auto;destruct (W x) as [z|] eqn:L;inversion Z;subst.
 - exists z. split;[exact (proj2 (proj2 (Wiring.typed (proj1 w) x L)))|]. split;auto;constructor;auto.
 - destruct (IH z (proj2 (proj2 (Wiring.typed (proj1 w) x L))) eq_refl) as [y [Y [P R]]].
   exists y. repeat split;auto;eapply Wiring.hop;eauto.
Qed.
Lemma chained : Wiring.chain_ok H V.
Proof.
 split;[exact typed|]. intros u U. destruct (Wiring.split_reach U) as [z [Z _]].
 destruct (onto u (proj1 (typed _ Z))) as [x [X I]].
 destruct (lower U X (eq_sym I)) as [y [Y [K T]]].
 assert (x=y) by (apply inj;congruence). subst. exact (Wiring.free (proj1 w) T).
Qed.
Lemma commutes x : live G x -> resolve H V (f x)=f (resolve G W x).
Proof.
 intro X. unfold resolve. apply Wiring.terminal_unique;[exact chained| |].
 - destruct (Wiring.resolves G W x) as [E|E];[left;now rewrite <-E|right;now apply lift].
 - rewrite first;[now rewrite (Wiring.terminal x (proj1 w))|exact (Wiring.surviving x (proj1 w) X)].
Qed.
Lemma ancestor x y : live G x -> live G y ->
 Wiring.anc H V (f x) (f y)=Wiring.anc G W x y.
Proof.
 intros X Y. apply Wiring.equal_booleans.
 rewrite (Wiring.anc_iff _ _ chained), (Wiring.anc_iff _ _ (proj1 w)).
 split;[|apply lift]. intro B. destruct (lower B Y eq_refl) as [z [Z [L A]]].
 rewrite (inj X Z L);auto.
Qed.
Lemma sum_heads (l:list nat) (a:nat->list nat) (p:nat->bool) :
 length (filter p (flat_map a l)) =
 Wiring.vsum l (fun x=>length (filter p (a x))).
Proof. induction l;simpl;auto. rewrite filter_app,length_app,IHl;auto. Qed.
Lemma same_counts X Y l :
 (forall x,In x l -> X (f x)=Y x) ->
 length (filter X (map f l))=length (filter Y l).
Proof.
 induction l as [|a l IH];simpl;auto. intro K. rewrite K;[|auto]. specialize (IH ltac:(auto)).
 destruct (Y a);simpl;auto.
Qed.
Theorem transport_load x (X:live G x) : Wiring.load H V (f x)=Wiring.load G W x.
Proof.
 unfold Wiring.load,Wiring.heads. rewrite !sum_heads.
 change (Wiring.vsum (verts H) (fun y=>length (filter (Wiring.anc H V (f x)) (args H y)))=
   Wiring.vsum (verts G) (fun y=>length (filter (Wiring.anc G W x) (args G y)))).
 rewrite <-(vsum_perm _ (proj1 F)),vsum_map. apply Wiring.vsum_ext;intros y Y.
 rewrite <- (proj2 (proj2 (proj2 F _ Y))). apply same_counts;intros z Z.
 apply ancestor;auto. exact (closed_args g _ _ Y Z).
Qed.
Theorem transport_valid : Wiring.valid H V.
Proof.
 split;[exact chained|]. intros y. destruct (in_dec Nat.eq_dec y (verts H)) as [Y|Y].
 - destruct (onto y Y) as [x [X <-]]. change (Wiring.load H V (f x)<=roots H (f x)).
   rewrite (transport_load x X), <- (proj1 (proj2 (proj2 F x X))). apply w.
 - unfold Wiring.load. assert (Z:filter (Wiring.anc H V y) (Wiring.heads H)=nil).
   { destruct (filter _ _) as [|a l] eqn:E;auto. exfalso.
     assert (A:In a (filter (Wiring.anc H V y) (Wiring.heads H))) by (rewrite E;simpl;auto).
     apply filter_In in A;destruct A as [_ A]. apply (Wiring.anc_iff _ _ chained) in A.
     apply Y. clear E. induction A;auto. exact (proj2 (proj2 (typed _ H0))). }
   rewrite Z;simpl;lia.
Qed.
Theorem transport_output : equimorphism (output G W) (output H V) f.
Proof.
 split.
 - apply NoDup_Permutation.
   + apply RootMaps.nd_image;[exact (once (output_ok g w))|].
     intros x y X Y. apply output_live in X,Y;apply inj;[apply X|apply Y].
   + exact (once (output_ok h transport_valid)).
   + intro y. rewrite in_map_iff. split.
     * intros [x [<- X]]. apply output_live in X. apply output_live.
       rewrite correspond;[split;[apply image|]|];apply X.
     * intro Y. change (live (output H V) y) in Y. apply output_live in Y.
       destruct (onto y (proj1 Y)) as [x [X <-]]. exists x;split;auto.
       apply output_live;split;auto. rewrite <-(correspond x X);apply Y.
 - intros x X. apply output_live in X. destruct X as [X K].
   destruct (proj2 F x X) as [L [R P]]. split;[exact L|]. split.
   + change (roots G x-Wiring.load G W x=roots H (f x)-Wiring.load H V (f x)).
     now rewrite R,transport_load.
   + change (map f (map (resolve G W) (args G x))=map (resolve H V) (args H (f x))).
     rewrite <-P,!map_map. apply map_ext_in;intros z Z. symmetry. apply commutes.
     exact (closed_args g _ _ X Z).
Qed.
Theorem transport_coherent : coherent G W -> coherent H V.
Proof.
 intros [M N]. split.
 - intros x y X Y K. destruct (onto x X) as [u [U <-]],(onto y Y) as [v [Z <-]].
   rewrite !correspond;auto. apply M;auto. rewrite (proj1 (proj2 F u U)),(proj1 (proj2 F v Z));auto.
 - intros x y X Y K R T. destruct (onto x X) as [u [U <-]],(onto y Y) as [v [Z <-]].
   rewrite correspond in R,T;auto. rewrite !commutes;auto.
   rewrite <-(proj1 (proj2 F u U)),<-(proj1 (proj2 F v Z)) in K.
   pose proof (N _ _ U Z K R T) as A.
   pose proof (equimorphism_rel transport_output (output_ok g w)) as B.
   eapply bisim_trans;[apply bisim_sym,B;exact (Wiring.rho_in u (proj1 w) U)|].
   eapply bisim_trans;[exact A|apply B;exact (Wiring.rho_in v (proj1 w) Z)].
Qed.
End Rename.
