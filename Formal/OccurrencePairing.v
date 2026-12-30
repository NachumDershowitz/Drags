(* Individual roots in Section 7.  The name of an occurrence is its
   position in a list of owners.  Repeating an owner does not identify
   positions.  A permutation of a list of owners is a reindexing of
   the multiset of occurrences. *)
From Coq Require Import List Arith Lia Permutation.
Require Import Sharing.
Import ListNotations.
Set Implicit Arguments.

Definition owners (D:graph) :=
 flat_map (fun x => repeat x (roots D x)) (verts D).
Definition order_of D xs := Permutation (owners D) xs.
Definition paired_at (xs ys:list nat) x y :=
 exists n, nth_error xs n=Some x /\ nth_error ys n=Some y.
Definition pairing D E xs ys :=
 order_of D xs /\ order_of E ys /\ length xs=length ys.
Definition indexed_sharing D E xs ys :=
 equal_values D E /\ pairing D E xs ys /\ Forall2 (bisim D E) xs ys.

Lemma root_live D xs (P:order_of D xs) x (X:In x xs) : live D x.
Proof.
 pose proof (Permutation_in x (Permutation_sym P) X) as K.
 unfold owners in K. apply in_flat_map in K. destruct K as [y [I H]].
 apply repeat_spec in H. now subst.
Qed.

Lemma root_count D xs (P:order_of D xs) (O:graph_ok D) x (X:live D x) :
 count_occ Nat.eq_dec xs x=roots D x.
Proof.
 rewrite <- (proj1 (Permutation_count_occ Nat.eq_dec _ _) P x).
 unfold owners. pose proof (once O) as N. unfold live in X.
 induction N as [|y l U N IH]; [contradiction|].
 cbn [flat_map]. rewrite count_occ_app. destruct (Nat.eq_dec y x) as [->|Y].
 - rewrite count_occ_repeat_eq by reflexivity.
   assert (H:~ In x (flat_map (fun y=>repeat y (roots D y)) l)).
   { intro K. apply in_flat_map in K. destruct K as [z [I J]].
     apply repeat_spec in J. subst; contradiction. }
   apply (count_occ_not_In Nat.eq_dec) in H. lia.
 - rewrite count_occ_repeat_neq by congruence.
   destruct X as [F|I];[congruence|]. now apply IH.
Qed.

Lemma paired_point (R:relation) xs ys :
 Forall2 R xs ys -> forall x y, paired_at xs ys x y -> R x y.
Proof.
 induction 1 as [|a b l k A H IH]; intros x y [n [B C]]; destruct n; simpl in *;
 try discriminate.
 - inversion B; inversion C; now subst.
 - apply IH. exists n;auto.
Qed.
Lemma paired_reverse xs ys x y :
 paired_at xs ys x y -> paired_at ys xs y x.
Proof. intros [n [X Y]];exists n;auto. Qed.

Definition marked (p:nat->bool) (x:nat) := if p x then 1 else 0.
Lemma markings p x n :
 Wiring.vsum (repeat x n) (marked p) = if p x then n else 0.
Proof.
 unfold marked. induction n as [|n IH]; simpl; destruct (p x) eqn:H;auto;
 rewrite H in IH; simpl;lia.
Qed.
Lemma root_mass D xs (P:order_of D xs) p :
 mass D p=Wiring.vsum xs (marked p).
Proof.
 rewrite <- (vsum_perm _ P). unfold mass,weight,owners.
 induction (verts D) as [|x l IH]; [reflexivity|].
 cbn [flat_map Wiring.vsum]. now rewrite vsum_plus,markings,IH.
Qed.

Lemma marked_witness p l : 0<Wiring.vsum l (marked p) ->
 exists x, In x l /\ p x=true.
Proof.
 induction l as [|a l IH];[simpl;lia|]. cbn [Wiring.vsum]. unfold marked at 1.
 destruct (p a) eqn:A;intro H.
 - exists a;split;auto;now left.
 - destruct (IH H) as [x [X Y]];exists x; split;auto;now right.
Qed.

Lemma pointed_test D E x :
 agree D E (compare_vertices D D x) (compare_vertices D E x).
Proof.
 intros u v V. apply Wiring.equal_booleans. rewrite !compare_spec.
 split; intro A.
 - exact (bisim_trans A V).
 - exact (bisim_trans A (bisim_sym V)).
Qed.

(* Choose a mate for the first occurrence, move it to the front, and
   subtract one on both sides.  The induction keeps all class counts,
   even if several occurrences still have the same owner. *)
Lemma match_counts D E (d:graph_ok D) xs ys
 (L:forall x,In x xs -> live D x)
 (H:forall p q, agree D E p q ->
          Wiring.vsum xs (marked p)=Wiring.vsum ys (marked q)) :
 exists zs, Permutation ys zs /\ Forall2 (bisim D E) xs zs.
Proof.
 revert ys H. induction xs as [|x xs IH];intros ys H.
 - specialize (H (fun _=>true) (fun _=>true) (fun _ _ _=>eq_refl)).
   destruct ys as [|y ys];[exists [];split;constructor|]. discriminate.
 - assert (A:compare_vertices D D x x=true).
   { apply compare_spec,bisim_refl;auto. apply L;now left. }
   pose proof (H _ _ (@pointed_test D E x)) as B.
   assert (C:0<Wiring.vsum ys (marked (compare_vertices D E x))).
   { rewrite <- B. cbn [Wiring.vsum]. unfold marked at 1. rewrite A;lia. }
   destruct (marked_witness _ _ C) as [y [Y V]].
   apply compare_spec in V. apply in_split in Y. destruct Y as [l [k ->]].
   assert (T:Permutation (l++y::k) (y::l++k)) by (symmetry;apply Permutation_middle).
   assert (F:forall p q, agree D E p q ->
          Wiring.vsum xs (marked p)=Wiring.vsum (l++k) (marked q)).
   { intros p q J. specialize (H p q J).
     rewrite (vsum_perm _ T) in H. cbn [Wiring.vsum] in H.
     assert (M:marked p x=marked q y) by (unfold marked;now rewrite (J x y V)).
     lia. }
   destruct (IH (fun z Z=>L z (or_intror Z)) _ F) as [zs [P R]].
   exists (y::zs);split;[eapply Permutation_trans;[exact T|apply perm_skip;exact P]|].
   constructor;assumption.
Qed.

Lemma paired_count D E p q (J:agree D E p q) xs ys :
 Forall2 (bisim D E) xs ys ->
 Wiring.vsum xs (marked p)=Wiring.vsum ys (marked q).
Proof.
 induction 1 as [|x y l k R B IH];[reflexivity|].
 cbn [Wiring.vsum]. rewrite IH. f_equal. unfold marked. now rewrite (J _ _ R).
Qed.

Lemma forget_occurrences D E xs ys : indexed_sharing D E xs ys -> sharing D E.
Proof.
 intros [A [[L [R _]] P]]. split;[exact A|]. intros p q J.
 rewrite (root_mass L p),(root_mass R q). exact (paired_count J P).
Qed.

Theorem choose_occurrences D E (d:graph_ok D) xs (L:order_of D xs) :
 sharing D E -> exists ys, indexed_sharing D E xs ys.
Proof.
 intros [V M].
 assert (H:forall p q, agree D E p q ->
          Wiring.vsum xs (marked p)=Wiring.vsum (owners E) (marked q)).
 { intros p q J. rewrite <- (root_mass L p),<- (@root_mass E (owners E)
    (Permutation_refl _) q). apply M;auto. }
 destruct (@match_counts D E d xs (owners E) (root_live L) H) as [zs [T B]].
 exists zs. split;[exact V|]. split;[|exact B].
 split;[exact L|]. split;[exact T|]. clear L H T. induction B; simpl;congruence.
Qed.

Theorem sharing_iff_occurrences D E (d:graph_ok D) :
 sharing D E <-> exists xs ys, indexed_sharing D E xs ys.
Proof.
 split.
 - intro H. exists (owners D).
   exact (@choose_occurrences D E d _ (Permutation_refl _) H).
 - intros [xs [ys A]]. exact (forget_occurrences A).
Qed.

Lemma indexed_identity D xs (d:graph_ok D) (L:order_of D xs) :
 indexed_sharing D D xs xs.
Proof.
 split;[exact (proj1 (sharing_refl d))|]. split;[split;auto|].
 apply all_diagonal. intros x X. apply bisim_refl;auto. exact (root_live L x X).
Qed.
Lemma indexed_inverse D E xs ys :
 indexed_sharing D E xs ys -> indexed_sharing E D ys xs.
Proof.
 intro K. split;[exact (proj1 (sharing_sym (forget_occurrences K)))|].
 destruct K as [_ [[L [R M]] B]]. split;[split;auto|].
 eapply all_mono;[|exact (all_flip B)]. intros;now apply bisim_sym.
Qed.
Lemma indexed_composition D E H xs ys zs :
 indexed_sharing D E xs ys -> indexed_sharing E H ys zs ->
 indexed_sharing D H xs zs.
Proof.
 intros K U. split;[exact (proj1 (sharing_trans (forget_occurrences K)
                            (forget_occurrences U)))|].
 destruct K as [_ [[L [_ M]] B]], U as [_ [[_ [R N]] J]].
 split;[split;[exact L|split;congruence]|].
 eapply all_mono; [|exact (all_chain B J)]. intros x z [y [A C]].
 exact (bisim_trans A C).
Qed.

Lemma listed_pairs (R:relation) xs ys :
 length xs=length ys ->
 (forall x y, paired_at xs ys x y -> R x y) ->
 Forall2 R xs ys.
Proof.
 revert ys. induction xs as [|x xs IH]; intros [|y ys] A B;
 simpl in A;try discriminate;constructor.
 - apply B. exists 0;auto.
 - apply IH;[lia|]. intros u v [n H]. apply B. exists (S n);exact H.
Qed.
Lemma paired_live D xs ys x y (P:order_of D xs) (T:paired_at xs ys x y) :
 live D x.
Proof.
 apply (root_live P). destruct T as [n [H _]]. eapply nth_error_In;eauto.
Qed.
