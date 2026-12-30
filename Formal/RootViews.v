Require Import TestUpgradeMain.
(* Enumeration-free comparison. Match the two normal results by ordinary
   sharing, then pull their owner lists back to the original inputs. *)
From Coq Require Import List Arith Lia Bool Permutation.
Require Import Sharing Indexed ChurchRosser Occurrence89 OccurrenceCalculus
  OccurrenceDecision FullCalculus FullRewriting OccurrencePresent OccurrencePairing RootOrbit.
Require Category RootMaps.
Import ListNotations.
Set Implicit Arguments.

Definition swap (a b i:nat) := if i =? a then b else if i =? b then a else i.
Lemma swap_back a b i : swap a b (swap a b i)=i.
Proof.
 unfold swap. destruct (Nat.eqb_spec i a) as [->|J];[destruct (Nat.eqb_spec b a);rewrite ?Nat.eqb_refl;congruence|]. destruct (Nat.eqb_spec i b) as [->|K];[rewrite Nat.eqb_refl;auto|]. destruct (Nat.eqb_spec i a);destruct (Nat.eqb_spec i b);congruence.
Qed.
Lemma pair_names l r : NoDup l -> NoDup r -> length l=length r ->
 exists p:perm, map p l = r.
Proof.
 intro Z. revert r. induction Z as [|a l A L IH]; intros r N H;destruct r as [|b k];try discriminate.
 - exists (@Perm (fun i=>i) (fun i=>i) (fun i=>eq_refl) (fun i=>eq_refl));auto.
 - inversion N as [|? ? B K];subst.
   destruct (IH k K (Nat.succ_inj _ _ H)) as [p <-].
   exists (@Perm (fun i=>swap (p a) b (p i)) (fun i=>undo p (swap (p a) b i))
     (fun i=>eq_trans (f_equal (undo p) (swap_back _ _ _)) (back p i))
     (fun i=>eq_trans (f_equal (swap (p a) b) (forth p _)) (swap_back _ _ _))).
   simpl. f_equal.
   + unfold swap. now rewrite Nat.eqb_refl.
   + apply map_ext_in. intros x X. unfold swap.
     destruct (Nat.eqb_spec (p x) (p a));[exfalso;apply A;now rewrite <- (inject p x a e)|].
     destruct (Nat.eqb_spec (p x) b);[subst;exfalso;apply B;apply in_map;auto|easy].
Qed.

Definition layout (X:named) n := singles X /\
 (forall x, rooted X x -> name X x<n) /\
 (forall i,i<n -> exists x,rooted X x /\ name X x=i).
Lemma initial_layout D xs (d:graph_ok D) (l:order_of D xs) :
 layout (present d l) (length xs).
Proof.
 split;[intros x X;apply present_single;exact X|]. split.
 - intros x X. exact (proj2 (rooted_copy X)).
 - intros i I. exists (unit_copy D i). split;[apply copy_rooted;auto|apply copy_name].
Qed.
Lemma carry_layout X Y n (L:layout X n) (A:aligned X Y) : layout Y n.
Proof.
 destruct L as [S [B M]]. split.
 - intros y V. destruct (proj2 A y V) as [x [U [_ [_ K]]]]. rewrite <- K. now apply S.
 - split.
   + intros y V. destruct (proj2 A y V) as [x [U [_ [E _]]]]. rewrite <- E. now apply B.
   + intros i I. destruct (M i I) as [x [U E]].
     destruct (proj1 A x U) as [y [_ [V [F _]]]]. exists y. split;congruence || auto.
Qed.
Lemma listed (X:named) xs (O:order_of X xs) x : In x xs <-> rooted X x.
Proof.
 split.
 - intro T. pose proof (root_live O x T) as U. split;[exact U|].
   rewrite <- (root_count O (well X) x U). now apply count_occ_In.
 - intros [U Q]. apply (count_occ_In Nat.eq_dec). rewrite (root_count O (well X) x U). exact Q.
Qed.

Lemma name_list X n (L:layout X n) xs (O:order_of X xs) :
 Permutation (seq 0 n) (map (name X) xs).
Proof.
 destruct L as [S [B V]]. apply NoDup_Permutation;[apply seq_NoDup| |].
 - assert (U:NoDup xs).
   { apply (NoDup_count_occ Nat.eq_dec). intro x. destruct (in_dec Nat.eq_dec x xs) as [T|T].
     - apply (listed X O) in T. rewrite (root_count O (well X) x (proj1 T)),(S x T). auto.
     - apply (count_occ_not_In Nat.eq_dec) in T;lia. }
   assert (R:forall x y,In x xs -> In y xs -> name X x=name X y -> x=y).
   { intros x y A C. exact (distinct X (proj1 (listed X O _) A) (proj1 (listed X O _) C)). }
   clear O. induction U as [|x l T U IH]; simpl;constructor.
   + intro E. apply in_map_iff in E as [y [E Y]]. apply T.
     rewrite <- (R y x);simpl;auto.
   + apply IH. intros;apply R;simpl;auto.
 - intro i. rewrite in_seq,in_map_iff. split.
   + intros [_ I]. destruct (V i I) as [x [T E]]. exists x. now rewrite (listed X O).
   + intros [x [<- T]]. split;[lia|apply B;now apply (listed X O)].
Qed.

Definition value_at (X:named) D i y :=
 exists x,rooted X x /\ name X x=i /\ bisim X D x y.

Lemma view_permute X D xs (L:order_of D xs) js n (d:graph_ok D)
 (U:layout X n) (V:equal_values X D) (P:Permutation (seq 0 n) js)
 (M:Forall2 (value_at X D) js xs) p (J:map (fn p) js=seq 0 (length xs)) :
 indexed (present d L) (num p X).
Proof.
 destruct U as [S [B C]].
 assert (R:forall i y,nth_error xs i=Some y ->
   exists z, rooted X z /\ p (name X z)=i /\ bisim X D z y).
 { intros i y I.
   assert (K:i<length xs) by (eapply at_bound;eauto).
   pose proof (f_equal (fun l=>nth_error l i) J) as T. simpl in T.
   rewrite nth_error_map,nth_error_seq,(proj2 (Nat.ltb_lt _ _) K) in T.
   destruct (nth_error js i) as [a|] eqn:H;[|discriminate].
   destruct (paired_point (x:=a) (y:=y) M (ex_intro _ i (conj H I))) as [z [Z [E F]]].
   exists z. split;auto. split;[rewrite E;now injection T|exact F]. }
 assert (A:forall u, rooted (present d L) u ->
   exists z,mates (present d L) (num p X) u z /\ bisim (present d L) (num p X) u z).
 { intros u W. destruct (rooted_copy W) as [E K].
   destruct (owner_at xs K) as [y H].
   destruct (R _ _ H) as [z [Z [F G]]].
   destruct (present_at d L _ H) as [_ [_ Y]].
   exists z. split.
   - split;[exact W|]. split;[exact Z|]. split.
     + exact (eq_sym F).
     + exact (eq_trans (present_single W) (eq_sym (S z Z))).
   - rewrite E. exact (bisim_trans Y (bisim_sym G)). }
 split;[exact (value_compose (present_values d L) (value_inverse V))|].
 split.
 - split.
   + intros x W. destruct (A x W) as [z [K _]]. eauto.
   + intros z Z. assert (T:In (name X z) js).
     { apply (Permutation_in _ P). apply in_seq. split;[lia|exact (B z Z)]. }
     assert (K:In (p (name X z)) (seq 0 (length xs))) by (rewrite <- J;now apply in_map).
     apply in_seq in K. destruct K as [_ K].
     exists (unit_copy D (p (name X z))). split;[apply copy_rooted;exact K|].
     split;[exact Z|]. split;[apply copy_name|].
     exact (eq_trans (copy_root D xs _) (eq_sym (S z Z))).
 - intros u z Y. destruct (A u (proj1 Y)) as [w [H K]].
   rewrite (mate_unique Y H). exact K.
Qed.

Definition take (xs js:list nat) := map (fun i=>nth i xs 0) js.
Lemma take_perm xs js (H:Permutation (seq 0 (length xs)) js) : Permutation xs (take xs js).
Proof.
 unfold take. pose proof (Permutation_map (fun i=>nth i xs 0) H) as K.
 now rewrite Category.map_indices in K.
Qed.
Lemma take_view D xs (d:graph_ok D) (L:order_of D xs) js
 (H:Permutation (seq 0 (length xs)) js) :
 Forall2 (value_at (present d L) D) js (take xs js).
Proof.
 assert (K:forall i,In i js -> i<length xs).
 { intros i I. pose proof (Permutation_in _ (Permutation_sym H) I) as J.
   apply in_seq in J;lia. }
 clear H. induction js as [|i js IH];simpl;constructor.
 - exists (unit_copy D i).
   exact (present_at d L i (nth_error_nth' xs 0 (K i (or_introl eq_refl)))).
 - apply IH. intros;apply K;now right.
Qed.

Lemma final_view (X:named) ps (O:order_of X ps) :
 Forall2 (value_at X X) (map (name X) ps) ps.
Proof.
 assert (T:forall x,In x ps -> rooted X x) by (intros x;apply (listed X O)).
 clear O. induction ps as [|x ps IH];simpl;constructor.
 - pose proof (T x (or_introl eq_refl)) as K. exists x. split;auto.
   split;[easy|exact (bisim_refl (well X) x (proj1 K))].
 - apply IH. intros;apply T;now right.
Qed.

Lemma placed D xs (d:graph_ok D) (L:order_of D xs)
 js (P:Permutation (seq 0 (length xs)) js) :
 exists (l:order_of D (take xs js)) (p:perm),
   indexed (present d l) (num p (present d L)) /\
   map (fn p) js=seq 0 (length js).
Proof.
 pose proof (Permutation_trans L (take_perm xs P)) as l.
 destruct (pair_names (Permutation_NoDup P (seq_NoDup _ _))
            (seq_NoDup (length js) 0) (eq_sym (length_seq (length js) 0))) as [p H].
 exists l,p. split;[|exact H].
 eapply view_permute;[apply initial_layout|apply present_values|exact P|apply take_view;auto|].
 unfold take. now rewrite length_map.
Qed.
Lemma arbitrary D xs ys (d:graph_ok D) (L:order_of D xs) (M:order_of D ys) :
 exists p:perm,indexed (present d M) (num p (present d L)).
Proof.
 pose proof (Permutation_trans (Permutation_sym M) L) as H.
 rewrite <- (Category.map_indices xs) in H.
 destruct (@Permutation_map_inv _ _ _ _ _ H) as [js [E B]]. subst ys.
 destruct (placed d L B) as [u [p [V _]]]. exists p.
 eapply named_trans;[|exact V]. apply present_indexed.
 exact (indexed_identity d M).
Qed.
Lemma both_orders D xs (d:graph_ok D) (L:order_of D xs)
 X (K:aligned (present d L) X) ps (O:order_of X ps) :
 exists ys (M:order_of D ys) (p:perm),
   indexed (present d M) (num p (present d L)) /\
   indexed (present (well X) O) (num p X).
Proof.
 pose proof (carry_layout (initial_layout d L) K) as J.
 pose proof (name_list J O) as R.
 destruct (placed d L R) as [m [p [F H]]]. exists _,m,p. split;[exact F|].
 eapply view_permute;[exact J|apply (proj1 (named_refl X))|exact R|exact (final_view X O)|].
 now rewrite length_map in H.
Qed.
Theorem after_two_paths A (Q:Rel named) (C:confluent_at A) (T:basis A Q) (S:sound A Q)
 D E xs ys (d:graph_ok D) (e:graph_ok E) (L:order_of D xs) (R:order_of E ys)
 P M (U:path (rewrite A) (present d L) P) (V:path (rewrite A) (present e R) M)
 (K:stable A P) (N:stable A M) :
 sharing P M <->
 exists vs ws (l:order_of D vs) (r:order_of E ws),
   length vs=length ws /\ theory Q (present d l) (present e r).
Proof.
 split.
 - intro H. destruct (proj1 (sharing_iff_present (well P) (well M)) H)
    as [ps [ms [O [B G]]]].
   destruct (both_orders (path_aligned U) O) as [vs [l [p [F I]]]].
   destruct (both_orders (path_aligned V) B) as [ws [r [q [J W]]]].
   exists vs,ws,l,r.
   assert (Z:theory Q (present d l) (present e r)).
   { apply (proj2 (all_bijections C T S U V K N F J)).
     exact (named_trans (named_sym I) (named_trans G W)). }
   split;[|exact Z].
   pose proof (proj1 (basis_frames T Z)) as X.
   exact (proj2 (proj2 (proj2 (present_aligned d e l r) (proj1 X)))).
 - intros [vs [ws [l [r [_ Z]]]]].
   destruct (arbitrary d L l) as [p F],(arbitrary e R r) as [q J].
   exact (RootMaps.forget_index (proj1 (all_bijections C T S U V K N F J) Z)).
Qed.
