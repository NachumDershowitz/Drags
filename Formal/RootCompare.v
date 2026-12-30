(* A Boolean sharing comparison and an occurrence-counting calculation.
   The executable test never calls the exhaustive search. *)
From Coq Require Import List Arith Lia Bool Permutation.
Require Import Sharing Indexed ChurchRosser Occurrence89 OccurrenceCalculus
  OccurrenceDecision FullCalculus FullRewriting OccurrencePresent OccurrencePairing RootOrbit
  RootViews TestUpgradeMain.
Import ListNotations.
Set Implicit Arguments.

Definition same_values D E :=
 forallb (fun x=>existsb (compare_vertices D E x) (verts E)) (verts D) &&
 forallb (fun y=>existsb (compare_vertices E D y) (verts D)) (verts E).
Lemma one_cover D E :
 forallb (fun x=>existsb (compare_vertices D E x) (verts E)) (verts D)=true
 <-> forall x,live D x -> exists y,bisim D E x y.
Proof.
 rewrite forallb_forall. split;intros H x X.
 - specialize (H x X). apply existsb_exists in H as [y [_ K]]. exists y;now apply compare_spec.
 - destruct (H x X) as [y K]. apply existsb_exists. exists y.
   split;[exact (proj1 (proj2 (bisim_step K)))|now apply compare_spec].
Qed.
Lemma same_values_spec D E : same_values D E=true <-> equal_values D E.
Proof.
 unfold same_values. rewrite andb_true_iff,!one_cover. split;intros [A B];split;auto;
 intros x X;destruct (B x X) as [y Y];exists y;apply bisim_sym;auto.
Qed.
Definition hits D E x l := Wiring.vsum l (marked (compare_vertices D E x)).
Definition balanced D E xs ys :=
 length xs = length ys /\
 forall x,live D x -> hits D D x xs=hits D E x ys.
Definition compare_roots D E :=
 (length (owners D) =? length (owners E)) &&
 forallb (fun x=> hits D D x (owners D) =? hits D E x (owners E)) (verts D).
Lemma comparison D E :
 compare_roots D E=true <-> balanced D E (owners D) (owners E).
Proof.
 unfold compare_roots,balanced. rewrite andb_true_iff,Nat.eqb_eq,forallb_forall.
 split;intros [L K];split;auto;intros;apply Nat.eqb_eq;apply K;auto.
Qed.

Lemma deduct D E x y xs ys zs
 (J:balanced D E (x::xs) ys) (T:Permutation ys (y::zs)) (A:bisim D E x y):
 balanced D E xs zs.
Proof.
 destruct J as [L H]. split;[pose proof (Permutation_length T);simpl in *;lia|].
 intros v V. specialize (H v V). unfold hits in *.
 rewrite (vsum_perm _ T) in H. cbn [Wiring.vsum] in H.
 unfold marked at 1 3 in H. rewrite (pointed_test v A) in H. now apply Nat.add_cancel_l in H.
Qed.
Lemma choose_balanced D E (d:graph_ok D) xs ys
 (U:forall x,In x xs -> live D x) (H:balanced D E xs ys) :
 exists zs, Permutation ys zs /\ Forall2 (bisim D E) xs zs.
Proof.
 revert ys H. induction xs as [|x l IH];intros ys H.
 - destruct H as [K _]. destruct ys;[exists [];split;constructor|discriminate].
 - pose proof (U x (or_introl eq_refl)) as X.
   assert (A:0<hits D E x ys).
   { rewrite <- (proj2 H x X). unfold hits. cbn [Wiring.vsum]. unfold marked at 1.
     rewrite (proj2 (compare_spec _ _ _ _) (bisim_refl d x X));lia. }
   destruct (marked_witness _ _ A) as [y [Y V]]. apply compare_spec in V.
   apply in_split in Y as [a [b ->]].
   pose proof (Permutation_sym (Permutation_middle a b y)) as T.
   destruct (IH (fun u h=>U u (or_intror h)) _ (deduct H T V)) as [r [R F]].
   exists (y::r). split;[eapply Permutation_trans;[exact T|apply perm_skip;exact R]|now constructor].
Qed.

Definition plain D E := same_values D E && compare_roots D E.
Theorem plain_spec D E (d:graph_ok D) : plain D E=true <-> sharing D E.
Proof.
 unfold plain. rewrite andb_true_iff,same_values_spec,comparison. split.
 - intros [V H].
   destruct (choose_balanced d (@root_live D _ (Permutation_refl _)) H) as [zs [R T]].
   apply (@forget_occurrences D E (owners D) zs). split;auto. split;[|exact T].
   split;[apply Permutation_refl|]. split;[auto|].
   rewrite (proj1 H). exact (Permutation_length R).
 - intros [B M]. split;[auto|]. split.
   + destruct (choose_occurrences d (Permutation_refl _) (conj B M))
       as [l [_ [[_ [Y K]] _]]]. rewrite K. symmetry;exact (Permutation_length Y).
   + intros x X. pose proof (M _ _ (@pointed_test D E x)) as K.
     rewrite (@root_mass D _ (Permutation_refl _)),(@root_mass E _ (Permutation_refl _)) in K. exact K.
Qed.

Definition decide_once (nf:named->named) D E (d:graph_ok D) (e:graph_ok E) :=
 let P := nf (@present D (owners D) d (Permutation_refl _)) in
 let M := nf (@present E (owners E) e (Permutation_refl _)) in
 plain P M.
Theorem decide_once_spec A (Q:Rel named) (C:confluent_at A)
 (T:basis A Q) (S:sound A Q)
 nf (F:computes_occurrences (acting A) (instance A) nf)
 D E (d:graph_ok D) (e:graph_ok E) :
 decide_once nf d e=true <->
 exists vs ws (l:order_of D vs) (r:order_of E ws),
   length vs=length ws /\ theory Q (present d l) (present e r).
Proof.
 destruct (F D _ d (Permutation_refl _)) as [L B],
          (F E _ e (Permutation_refl _)) as [R J].
 unfold decide_once. rewrite (plain_spec _ (well _)).
 exact (after_two_paths C T S L R B J).
Qed.

Theorem no_search A (Q:Rel named) (C:confluent_at A)
 (T:tests A Q) (S:sound A Q)
 nf (F:computes_occurrences (acting A) (instance A) nf)
 D E (d:graph_ok D) (e:graph_ok E) :
 decide_once nf d e=search_orders nf d e.
Proof.
 apply Wiring.equal_booleans.
 rewrite (decide_once_spec C (original_basis T) S F),(FullRewriting.some_bijection_decision C T S F).
 reflexivity.
Qed.

(* Exhaustive count with individual target occurrences represented by
   distinct vertices. Each branch consumes its chosen target once. *)
Fixpoint enumerate D E (xs ys:list nat) : nat :=
 match xs with
 | [] => match ys with []=>1|_=>0 end
 | x::l=>Wiring.vsum ys (fun y=>if compare_vertices D E x y then
         enumerate D E l (remove Nat.eq_dec y ys) else 0)
 end.
(* The factors of each class, read in list order, are n,n-1,...,1. *)
Fixpoint product D (xs:list nat) :=
 match xs with []=>1|x::l=>hits D D x xs * product D l end.

Lemma remove_one ys y (U:NoDup ys) (Y:In y ys) :
 Permutation ys (y::remove Nat.eq_dec y ys) /\ NoDup (remove Nat.eq_dec y ys).
Proof.
 apply in_split in Y as [a [b ->]]. destruct (NoDup_remove a b y U) as [N H].
 assert (K:remove Nat.eq_dec y (a++y::b)=a++b).
 { rewrite remove_app. simpl. destruct (Nat.eq_dec y y);[|congruence].
   rewrite <- remove_app. now apply notin_remove. }
 rewrite K. split;[symmetry;apply Permutation_middle|auto].
Qed.

Lemma sum_factor l p g k
 (M:forall y,In y l -> g y=marked p y * k):
 Wiring.vsum l g=Wiring.vsum l (marked p)*k.
Proof.
 induction l as [|y l IH];[reflexivity|]. cbn [Wiring.vsum].
 rewrite M by now left. rewrite IH by (intros;apply M;now right). lia.
Qed.
Lemma sum_some l g (V:Wiring.vsum l g>0) : exists y,In y l /\ 0<g y.
Proof.
 induction l as [|y l IH];cbn [Wiring.vsum] in V;[lia|].
 destruct (Nat.eq_dec (g y) 0) as [Z|Z].
 - destruct (IH ltac:(lia)) as [t [T K]]. exists t;split;[now right|auto].
 - exists y;split;[now left|lia].
Qed.

Lemma exhaustive_product D E xs ys (N:NoDup ys) (L:forall x,In x xs -> live D x)
 (M:balanced D E xs ys) : enumerate D E xs ys=product D xs.
Proof.
 revert ys N M. induction xs as [|x l IH];intros ys N M.
 - destruct M as [J _]. destruct ys;[easy|discriminate].
 - cbn [enumerate product]. rewrite (proj2 M x (L x (or_introl eq_refl))).
   apply sum_factor. intros y Y. unfold marked. destruct (compare_vertices D E x y) eqn:K;[|easy].
   rewrite Nat.mul_1_l. apply compare_spec in K.
   destruct (remove_one y N Y) as [H B].
   apply IH;[intros;apply L;now right|auto|exact (deduct M H K)].
Qed.
Lemma exhaustible D E xs ys (N:NoDup ys) (K:0<enumerate D E xs ys) :
 balanced D E xs ys.
Proof.
 revert ys N K. induction xs as [|x l IH];intros ys N K.
 - destruct ys;[split;intros;reflexivity|inversion K].
 - cbn [enumerate] in K. destruct (sum_some _ _ K) as [y [Y H]].
   destruct (compare_vertices D E x y) eqn:B;[apply compare_spec in B|lia].
   destruct (remove_one y N Y) as [U W]. destruct (IH _ W H) as [F G].
   split;[rewrite (Permutation_length U);simpl;lia|].
   intros u V. specialize (G u V). unfold hits in *.
   rewrite (vsum_perm _ U). cbn [Wiring.vsum]. rewrite G.
   unfold marked at 1 3. now rewrite (pointed_test u B).
Qed.

Theorem count_by_classes (X Y:named) (N:singles Y) :
 (if same_values X Y then enumerate X Y (owners X) (owners Y) else 0)
 = if plain X Y then product X (owners X) else 0.
Proof.
 assert (U:NoDup (owners Y)).
 { apply (NoDup_count_occ Nat.eq_dec). intro x. destruct (in_dec Nat.eq_dec x (owners Y)) as [T|T].
   - apply (listed Y (Permutation_refl _)) in T.
     rewrite (@root_count Y _ (Permutation_refl _) (well Y) x (proj1 T)),(N x T). auto.
   - apply (count_occ_not_In Nat.eq_dec) in T;lia. }
 unfold plain. destruct (same_values X Y);[simpl andb|easy].
 destruct (compare_roots X Y) eqn:B.
 - apply exhaustive_product;[auto|exact (@root_live X _ (Permutation_refl _))|now apply comparison].
 - destruct (Nat.eq_dec (enumerate X Y (owners X) (owners Y)) 0);[auto|].
   exfalso. assert (J:balanced X Y (owners X) (owners Y)) by (apply exhaustible;[auto|lia]).
   apply comparison in J. congruence.
Qed.
