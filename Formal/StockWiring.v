(* Concrete switchboards. The outer tree is omitted at the root.
   Lists of vertices below are actual disjoint traversals, not occurrences
   quotiented by their label or by the value of the substitution. *)
From Coq Require Import Arith Bool List Lia Sorting.Permutation.
Require Import Terms TermsForward ForestResult StockModel.
Import TermDrag NamedTrees ListNotations.
Set Implicit Arguments.

Definition partK (K:context) (k:list nat) := match K with root=>[]|_=>k end.
Definition above K (x:tree) (f:forest) :=
 match K with root=>f|_=>join x f end.
Definition entry (K:context) (o i:nat) := match K with root=>i|_=>o end.
Definition combined A K o k i u h v :=
 graph A (partK K [o] ++ i::h) (partK K k ++ u ++ v).
Definition ambient A K o k h v := graph A (partK K [o]++h) (partK K k++v).
Lemma shapeg A h v : shape (graph A h v)=A.
Proof. destruct A;auto. Qed.
Lemma cutD K k y : NoDup (k++y) -> NoDup (partK K k++y).
Proof. destruct K; simpl; auto. rewrite nd_parts; tauto. Qed.
Lemma part_sub K k : incl (partK K k) k.
Proof. destruct K;simpl;unfold incl;simpl;tauto. Qed.
Lemma above_views K A t o k f h v :
 view A t o k -> views A f h v ->
 views A (above K t f) (partK K [o]++h) (partK K k++v).
Proof. destruct K; simpl; auto using more. Qed.
Lemma assignment_split (w:W.Board) a b c d :
 length a=length c ->
 Forall2 (fun x y=>w x=Some y) (a++b) (c++d) ->
 Forall2 (fun x y=>w x=Some y) a c /\ Forall2 (fun x y=>w x=Some y) b d.
Proof.
 revert c. induction a; intros [|y c] H F; simpl in *; try discriminate.
 - auto using Forall2_nil.
 - inversion F as [|? ? ? ? E T];subst. destruct (IHa c ltac:(lia) T). auto using Forall2_cons.
Qed.
Lemma target_in (w:W.Board) a b :
 Forall2 (fun x y=>w x=Some y) a b ->
 forall y, In y b -> exists x, In x a /\ w x=Some y.
Proof.
 induction 1; simpl;intros z Z;[contradiction|]. destruct Z as [<-|Z];[eauto|].
 destruct (IHForall2 _ Z) as [i [I E]];eauto.
Qed.

(* Locations occupied by the pattern and its argument copies. *)
Definition program G w A K k u b z value i h v :=
 W.valid G w /\ injective w /\
 attached G w A b u h /\
 attached G w A (hole z value) (partK K k) (partK K [i]) /\
 (forall x, In x v -> w x=None) /\
 (forall x, In x (partK K k) ->
    if active A (hole z value) x then w x=Some i else w x=None).

Lemma compile_board A K z o k p i u b h v us hs vs
 (O:view A (fill K (spr z)) o k) (P:view A p i u)
 (S:views A (kids (inventory b p ++ us)) (h++hs) (v++vs))
 (F:views A (kids (inventory b p)) h v)
 (D:NoDup (partK K k++u++v++vs)) (Z:~In z (outside K)) :
 let G:=combined A K o k i u (h++hs) (v++vs) in
 exists w, program G w A K k u b z (inst (read b) p) i h (v++vs).
Proof.
 intro G. set (t:=inst (read b) p).
 set (d:=hole z t).
 pose proof (above_views K O (more P S)) as All.
 destruct (proj1 (nd_parts _ _) D) as [K0 [R N]].
 destruct (proj1 (nd_parts _ _) R) as [U [V M]].
 pose proof (proj1 (nd_parts _ _) (Permutation_NoDup
   (Permutation_sym (proj2 (balance A) _ _ _ All)) D)) as [ND _].
 assert (NT:NoDup (partK K [i]++h)).
 { destruct K; simpl in *.
   - inversion ND;subst;now apply (NoDup_app_remove_r h hs).
   - inversion ND;subst. now apply (NoDup_app_remove_r (i::h) hs). }
 assert (NP:NoDup (ports A d (partK K k) ++ ports A b u)).
 { apply nd_parts. split;[apply NoDup_filter;auto|]. split;[apply NoDup_filter;auto|].
   intros x I J. apply filter_In in I,J. apply (N _ (proj1 I)),in_app_iff;tauto. }
 assert (Len:length (ports A d (partK K k))=length (partK K [i])).
 { pose proof (proj1 (ports_read A d) _ _ _ O) as J.
   unfold d in J. rewrite (proj2 (one_hole K z t Z)) in J. apply (f_equal (@length tree)) in J.
   rewrite length_map in J. destruct K;auto. }
 assert (B:length (ports A b u)=length h).
 { rewrite <- (@view_size _ _ _ _ F), <- (proj1 (ports_read _ b) _ _ _ P),length_map. auto. }
 destruct (board_of NP NT ltac:(rewrite !length_app;lia)) as (w&AllW&Free&Inj&Targets).
 destruct (assignment_split w _ _ _ _ Len AllW) as [WK WP].
 assert (KH:forall x, In x (partK K k) ->
    if active A d x then w x=Some i else w x=None).
 { intros x X. destruct (active A d x) eqn:E.
   - assert (I:In x (ports A d (partK K k))) by (apply filter_In;auto).
     destruct (assigned w WK x I) as (y&Y&Yw).
     apply part_sub in Y. destruct Y as [<-|[]];auto.
   - apply Free. rewrite in_app_iff. intros [T|T];apply filter_In in T.
     + congruence || (destruct T;congruence).
     + apply (N _ X),in_app_iff;tauto. }
 assert (PK:forall x, In x u -> W.keep w x=negb (active A b x)).
 { intros x X. destruct (active A b x) eqn:E;simpl.
   - assert (I:In x (ports A b u)) by (apply filter_In;auto).
     destruct (assigned w WP x I) as (y&Y&Yw). unfold W.keep;now rewrite Yw.
   - apply W.kept,Free. rewrite in_app_iff. intros [T|T];apply filter_In in T.
     + apply (N _ (proj1 T)),in_app_iff;auto.
     + destruct T;congruence. }
 assert (VF:forall x, In x (v++vs) -> w x=None).
 { intros x X;apply Free. rewrite in_app_iff. intros [T|T];apply filter_In in T.
   - apply (N _ (proj1 T)),in_app_iff;auto.
   - exact (M _ (proj1 T) X). }
 assert (Iu:In i u) by eauto using contains.
 assert (edges:forall x y, w x=Some y ->
    (In x (partK K k) /\ y=i \/ In x u /\ In y (v++vs)) /\ exists a, mark A x=inr a).
 { intros x y E.
   assert (I:In x (ports A d (partK K k)++ports A b u)).
   { destruct (in_dec Nat.eq_dec x (ports A d (partK K k)++ports A b u));auto. specialize (Free x n);congruence. }
   apply in_app_iff in I as [T|T].
   - apply filter_In in T as [X J]. destruct (variable_port _ _ _ J) as (a&?&L&_).
     specialize (KH _ X); rewrite J in KH. split;[left;split;congruence|eauto].
   - destruct (assigned w WP x T) as (r&Y&Yw). apply filter_In in T as [X J].
     destruct (variable_port _ _ _ J) as (a&?&L&_).
     assert (r=y) by congruence. subst r. split;[right;split;auto|eauto].
     apply in_app_iff;left;exact (@hsubset _ _ _ _ F _ Y). }
 assert (C:W.chain_ok G w).
 { split.
   - intros x y E. destruct (edges _ _ E) as [I L].
     unfold W.sprout,G,combined;simpl. rewrite !in_app_iff. destruct I as [[X ->]|[X Y]];[tauto|apply in_app_iff in Y;tauto].
   - set (rank:=fun x=> if in_dec Nat.eq_dec x (partK K k) then 2
                         else if in_dec Nat.eq_dec x u then 1 else 0).
     assert (drop:forall x y,w x=Some y -> rank y < rank x).
     { intros x y E. unfold rank. destruct (proj1 (edges x y E)) as [[X ->]|[X Y]].
       - assert (~In i (partK K k)) by (intro J; apply (N _ J),in_app_iff;auto).
         repeat destruct in_dec;try contradiction;lia.
       - assert (~In y (partK K k)) by (intro J; apply (N _ J),in_app_iff;auto).
         assert (~In y u) by (intro J;apply (M _ J);auto).
         repeat destruct in_dec;try contradiction;lia. }
     assert (path:forall x y,W.reaches w x y -> rank y < rank x).
     { induction 1;eauto; eapply Nat.lt_trans;eauto. }
     intros x X; specialize (path x x X);lia. }
 assert (Vw:W.valid G w).
 { split;auto. eapply capacity;[exact All|exact D|auto|auto|].
   intros x y E. specialize (Targets _ _ E). apply in_app_iff in Targets.
   apply in_app_iff;right;simpl. destruct Targets as [T|T].
   - apply part_sub in T; simpl in T;tauto.
   - rewrite in_app_iff;auto. }
 exists w. split;auto. split;auto. split;[split;auto|]. split;[|auto].
 split;[|auto]. intros x X. specialize (KH _ X). unfold W.keep;fold d.
 destruct (active A d x);now rewrite KH.
Qed.
