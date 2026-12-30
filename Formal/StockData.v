(* Recover the ordinary extension data and identify every occupied
   copy head, even when the common forest is enumerated differently. *)
From Coq Require Import Arith Bool List Sorting.Permutation.
Require Import Terms TermsForward StockModel StockWiring StockTargets.
Import TermDrag NamedTrees ListNotations.
Set Implicit Arguments.

Lemma stock_data A K z o k p i u b h v us hs vs c m (w:W.Board)
 (O:view A (fill K (spr z)) o k) (P:view A p i u)
 (S:views A (kids (inventory b p ++ us)) (h++hs) (v++vs))
 (F:views A (kids (inventory b p)) h v)
 (D:NoDup (partK K k++u++v++vs))
 (Ph:Permutation (h++hs) c) (Pm:Permutation (v++vs) m) :
 let G:=combined A K o k i u (h++hs) (v++vs) in
 program G w A K k u b z (inst (read b) p) i h (v++vs) ->
 Sg.coherent G w ->
 product_data G (ambient A K o k c m) (graph A [i] u) w i /\
 (forall y,In y c -> ((exists x, w x=Some y) <-> In y h)).
Proof.
 intros G (V&I&[Keep [Bind Ch]]&Frame&Off&Cross) C.
 destruct (proj1 (nd_parts _ _) D) as [Dk [Du N]].
 destruct (proj1 (nd_parts _ _) Du) as [U0 [V0 Q]].
 assert (M:forall x, In x m <-> In x (v++vs)).
 { intros;split;eauto using Permutation_in,Permutation_sym. }
 assert (H:forall x, In x c <-> In x (h++hs)).
 { intros;split;eauto using Permutation_in,Permutation_sym. }
 assert (L:incl (partK K [o]) (partK K k)).
 { destruct K;simpl;intros x X;[contradiction|].
   destruct X as [<-|[]];exact (contains O). }
 assert (J:In i u) by exact (contains P).
 assert (disj:forall x, In x u -> ~In x (partK K k++m)).
 { intros x X Y. apply in_app_iff in Y as [Y|Y].
   - apply (N x Y),in_app_iff;auto.
   - apply (Q x X),M;auto. }
 assert (outside:forall y, In y c -> In y m).
 { intros y Y;apply M. exact (hsubset S y (proj1 (H y) Y)). }
 assert (target:forall x y, In x u -> w x=Some y -> In y h).
 { intros x y X Y.
   assert (A1:In x (ports A b u)).
   { apply filter_In. split;[exact X|]. specialize (Keep x X).
     unfold W.keep in Keep. rewrite Y in Keep. destruct (active A b x);simpl in Keep;congruence. }
   destruct (assigned w Bind x A1) as [y' [I' E]]. rewrite Y in E.
   now inversion E;subst. }
 assert (source:forall x y, In x (partK K k++m) -> w x=Some y -> y=i).
 { intros x y X Y. apply in_app_iff in X as [X|X].
   - specialize (Cross x X). destruct (active _ _ _);congruence.
   - apply M in X. specialize (Off x X);congruence. }
 assert (U:W.union_data (graph A [i] u) (ambient A K o k c m) G).
 { constructor;[|intros;split;reflexivity|intros;split;reflexivity].
   intro x. change (In x (partK K k++u++v++vs) <-> In x u \/ In x (partK K k++m)).
   rewrite !in_app_iff,M,in_app_iff;tauto. }
 split.
 - split;[exact U|]. split.
   { exact (forest_ok (above_views K O (more P S)) D). }
   split;[exact disj|]. split.
   { intros x X. change (In x u) in X.
     change (indicator (partK K [o]++i::h++hs) x = indicator [i] x).
     assert (Nk:~In x (partK K [o])).
     { intro Y;apply (disj x X),in_app_iff; left;auto. }
     assert (Nh:~In x (h++hs)).
     { intro Y;exact (Q x X (hsubset S x Y)). }
     assert (E: In x (partK K [o]++i::h++hs) <-> In x [i]).
     { rewrite in_app_iff. simpl. tauto. }
     unfold indicator. destruct in_dec,in_dec;auto;tauto. }
   split.
   { intros x X. change (In x (partK K k++m)) in X.
     assert (Ne:i<>x) by (intro E;subst;exact (disj _ J X)).
     change (indicator (partK K [o]++i::h++hs) x = indicator (partK K [o]++c) x).
     rewrite <- (same_indicator (Permutation_app_head (partK K [o]) Ph)).
     assert (E: In x (partK K [o]++i::h++hs) <-> In x (partK K [o]++h++hs)).
     { rewrite (in_app_iff (partK K [o]) (i::h++hs)), (in_app_iff (partK K [o]) (h++hs)).
       simpl. tauto. }
     unfold indicator. destruct in_dec,in_dec;auto;tauto. }
   split;[exact V|]. split;[exact C|]. split;[|exact source].
   intros x y X Y. apply in_app_iff. right. apply M,in_app_iff.
   left. exact (hsubset F y (target x y X Y)).
 - intros y Y. split.
   + intros [x E]. destruct (@W.typed _ _ (proj1 V) _ _ E) as [X _].
     destruct (proj1 (W.either_side U x) X) as [B|B]; [eapply target;eauto|].
     pose proof (source x y B E) as Eq. subst y.
     exfalso. apply (disj i J),in_app_iff;right;now apply outside.
   + intro T. destruct (target_in w Bind y T) as [x [_ E]]. eauto.
Qed.
