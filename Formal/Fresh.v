(* A single fresh copy of two equimorphic contexts, Section 7. *)
From Coq Require Import List Arith Lia Permutation.
Require Import Sharing RootMaps.
Set Implicit Arguments.
Definition static P C G :=
 Wiring.union_data P C G /\ graph_ok G /\
 (forall x,live P x -> ~ live C x) /\
 (forall x,live P x -> roots G x=roots P x) /\
 (forall x,live C x -> roots G x=roots C x).
Definition choose {A:Type} P (p c:nat->A) x :=
 if in_dec Nat.eq_dec x (verts P) then p x else c x.
Definition combine P C := Graph (verts P++verts C)
 (choose P (label P) (label C)) (choose P (args P) (args C))
 (choose P (roots P) (roots C)).
Lemma own {A:Type} P (p c:nat->A) x : live P x -> choose P p c x=p x.
Proof. unfold choose;intros X;destruct in_dec;[auto|contradiction]. Qed.
Lemma other {A:Type} P (p c:nat->A) x : ~live P x -> choose P p c x=c x.
Proof. unfold choose;intros X;destruct in_dec;[contradiction|auto]. Qed.
Lemma combined P C (p:graph_ok P) (c:graph_ok C) (D:forall x,live P x-> ~live C x) :
 static P C (combine P C).
Proof.
 assert (N:forall x,live C x-> ~live P x) by (intros x X Y;exact (D _ Y X)).
 unfold static,combine. split.
 - constructor.
   + intro;simpl;apply in_app_iff.
   + intros x X;simpl;rewrite !own;auto.
   + intros x X;simpl;rewrite !other;auto.
 - split.
   + constructor;unfold verts,args,label,live;simpl.
     * apply NoDup_app;auto;[apply (once p)|apply (once c)].
     * intros x y X Y. apply in_app_iff in X. apply in_app_iff.
       destruct X as [X|X];[rewrite own in Y;auto;left;eapply closed_args;eauto|
                            rewrite other in Y;[right;eapply closed_args;eauto|apply N;auto]].
     * intros x a X Y. apply in_app_iff in X. destruct X as [X|X].
       -- rewrite own in Y;auto. rewrite own;auto. exact (leaf p _ X Y).
       -- rewrite other in Y;[|apply N;auto]. rewrite other;[exact (leaf c _ X Y)|apply N;auto].
   + split;auto. split;intros x X;[apply own|apply other];auto.
Qed.
Definition shift n D :=
 Graph (map (Nat.add n) (verts D)) (fun x=>label D (x-n))
 (fun x=>map (Nat.add n) (args D (x-n))) (fun x=>roots D (x-n)).
Lemma shift_map n D : equimorphism D (shift n D) (Nat.add n).
Proof.
 split;[apply Permutation_refl|]. intros x X.
 change (label D x=label D (n+x-n) /\ roots D x=roots D (n+x-n) /\
  map (Nat.add n) (args D x)=map (Nat.add n) (args D (n+x-n))).
 replace (n+x-n) with x by lia;auto.
Qed.
Lemma shift_ok n D (d:graph_ok D) : graph_ok (shift n D).
Proof.
 constructor.
 - apply nd_image;[exact (once d)|intros;simpl in *;lia].
 - intros x y X Y. apply in_map_iff in X,Y.
   destruct X as [u [<- U]],Y as [v [<- V]].
   replace (n+u-n) with u in V by lia. apply in_map. exact (closed_args d _ _ U V).
 - intros x a X L. apply in_map_iff in X. destruct X as [u [<- U]].
   change (label D (n+u-n)=inr a) in L.
   change (map (Nat.add n) (args D (n+u-n))=nil).
   replace (n+u-n) with u in * by lia. rewrite (leaf d _ U L);auto.
Qed.
Lemma sum_perm P C G (S:static P C G) (p:graph_ok P) (c:graph_ok C) :
 Permutation (verts G) (verts P++verts C).
Proof.
 destruct S as [B [g [N _]]]. apply NoDup_Permutation;[exact (once g)| |].
 - apply NoDup_app;auto;[exact (once p)|exact (once c)].
 - intro x. rewrite in_app_iff. apply (Wiring.either_side B).
Qed.
Definition extend P (i:nat->nat) := choose P (fun x=>x) i.
Lemma extension_on_context P C G (S:static P C G) i x :
 live C x -> extend P i x=i x.
Proof. intros X;apply other. intro Y. exact (proj1 (proj2 (proj2 S)) _ Y X). Qed.
Lemma extend_iso P C G E i (p:graph_ok P) (c:graph_ok C)
 (S:static P C G) (I:equimorphism C E i) (N:forall x,live P x-> ~live E x) :
 equimorphism G (combine P E) (extend P i).
Proof.
 assert (ID:forall x,live P x -> extend P i x=x) by (intros;apply own;auto).
 pose proof (extension_on_context S i) as EC.
 split.
 - eapply Permutation_trans;[apply Permutation_map;exact (sum_perm S p c)|].
   rewrite map_app,(map_ext_in (extend P i) (fun x=>x) (verts P) ID),map_id,
     (map_ext_in (extend P i) i (verts C) EC).
   apply Permutation_app_head;exact (proj1 I).
 - intros x X. destruct S as [A [B [D [H J]]]].
   destruct (proj1 (Wiring.either_side A x) X) as [L|L].
   + rewrite ID;auto. destruct (Wiring.part_left A x L) as [Y Z].
     change (label G x=choose P (label P) (label E) x /\
      roots G x=choose P (roots P) (roots E) x /\
      map (extend P i) (args G x)=choose P (args P) (args E) x).
     rewrite !own;auto. split;[exact Y|]. split;[auto|].
     change (args G x=args P x) in Z. rewrite Z.
     rewrite (map_ext_in _ (fun y=>y) (args P x));[apply map_id|].
     intros y T;apply ID. exact (closed_args p _ _ L T).
   + rewrite EC;auto. destruct (Wiring.part_right A x L) as [Y Z].
     assert (M:~live P (i x)).
     { intro R. apply (N _ R). eapply Permutation_in;[exact (proj1 I)|apply in_map;auto]. }
     change (label G x=choose P (label P) (label E) (i x) /\
      roots G x=choose P (roots P) (roots E) (i x) /\
      map (extend P i) (args G x)=choose P (args P) (args E) (i x)).
     rewrite !other;auto. change (label G x=label C x) in Y.
     change (args G x=args C x) in Z.
     rewrite Y,(J _ L),Z. rewrite (map_ext_in _ i (args C x)).
     * apply (proj2 I _ L).
     * intros y T;apply EC. exact (closed_args c _ _ L T).
Qed.
Lemma high (l:list nat) : exists n,forall x,In x l -> x<n.
Proof.
 induction l as [|a l [n N]];[exists 0;intros;contradiction|].
 exists (S (a+n)). intros x [<-|X];[lia|specialize (N x X);lia].
Qed.
Lemma compose_shift C D k n (I:equimorphism C D k) :
 equimorphism C (shift n D) (fun x=>n+k x).
Proof.
 split.
 - rewrite <- map_map;apply Permutation_map;apply I.
 - intros x X. destruct (proj2 I x X) as [L [M R]].
   assert (Z:live D (k x)) by (eapply Permutation_in;[exact (proj1 I)|apply in_map;auto]).
   destruct (proj2 (shift_map n D) _ Z) as [A [B H]].
   rewrite L,M,<-map_map,R. auto.
Qed.

Require TermTransport.
Theorem fresh : TermTransport.choose_fresh.
Proof.
 intros P Q C D G H k p q c d g h K A B.
 destruct (high (verts P++verts Q)) as [n N].
 assert (M:forall x,live (shift n D) x -> n<=x).
 { intros x X. apply in_map_iff in X. destruct X as [y [<- _]];lia. }
 assert (Y:forall x,live P x-> ~live (shift n D) x).
 { intros x X Z. specialize (M _ Z). specialize (N x ltac:(apply in_or_app;auto));lia. }
 assert (Z:forall x,live Q x-> ~live (shift n D) x).
 { intros x X U. specialize (M _ U). specialize (N x ltac:(apply in_or_app;auto));lia. }
 pose proof (shift_ok n d) as e. pose proof (shift_map n D) as j.
 pose proof (compose_shift n K) as i.
 exists (shift n D),(combine P (shift n D)),(combine Q (shift n D)),
    (fun x=>n+k x),(Nat.add n),(extend P (fun x=>n+k x)),(extend Q (Nat.add n)).
 split;auto. split;[exact (combined p e Y)|]. split;[exact (combined q e Z)|].
 split;[exact i|]. split;[exact j|].
 split;[exact (extend_iso p c A i Y)|]. split;[exact (extend_iso q d B j Z)|].
 split;[intros;apply own;auto|]. split;[intros;apply own;auto|].
 split;[exact (extension_on_context A _)|].
 split;[exact (extension_on_context B _)|auto].
Qed.

(* Theorem 93 and Lemma 94 with independent context and endpoint names. *)
Theorem term_correspondence l r X Y s t a b :
 Terms.TermDrag.good_rule l r ->
 TermsForward.NamedTrees.encoded X s a ->
 TermsForward.NamedTrees.encoded Y t b ->
 (Terms.TermDrag.term_step l r s t <-> TermTransport.independent_step l r X Y).
Proof. exact (@TermTransport.independent_correspondence l r X Y s t a b fresh). Qed.
