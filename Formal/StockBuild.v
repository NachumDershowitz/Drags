(* One common extension, enumerated independently on each side. *)
From Coq Require Import Arith List Lia Sorting.Permutation.
Require Import Terms TermsForward ForestResult StockModel StockWiring
               StockSide StockData StockTargets.
Import TermDrag NamedTrees ListNotations.
Set Implicit Arguments.

(* Both the original target head and the tree at that head are recorded. *)
Definition assigned_values A u (b:table) (w:W.Board) C (c:list nat) :=
 forall x a,In x u -> mark A x=inr a ->
  exists y q, In y c /\ w x=Some y /\ b a=Some q /\ read_graph C y q.
Definition frame_domain A K k z (w:W.Board) :=
 forall x,In x (partK K k) -> (w x=None <-> active A (hole z (spr 0)) x=false).

Definition spare_at (w:W.Board) c hs :=
 forall y, In y hs <-> In y c /\ ~exists x, w x=Some y.

Theorem realize_one A K z o k p i u b stock c m us
 (O:view A (fill K (spr z)) o k) (P:view A p i u)
 (S:views A (kids stock) c m)
 (D:NoDup (k++u++m)) (Z:~In z (outside K))
 (Bound:forall a,In a (vars p) -> exists q,b a=Some q)
 (Clear:forall a, In a (outside K) \/
     (exists q,In q stock /\ In a (vars q)) -> b a=None)
 (Zp:~In z (vars p)) (Zs:forall q,In q stock -> ~In z (vars q))
 (M:Permutation stock (inventory b p++us)) :
 let C:=ambient A K o k c m in
 exists G w hs,
   inequality_side K z p (graph A [i] u) C G w i (entry K o i) /\
   assigned_values A u b w C c /\ frame_domain A K k z w /\
   (forall x, In x m -> w x=None) /\
   omitted A w stock c m us /\ spare_at w c hs /\
   forest_encoded (W.wired G w) (join (fill K (inst (read b) p)) (kids us))
    (W.rho G w (entry K o i)::hs).
Proof.
 intro C.
 destruct (reorder M S) as (hs'&vs'&All&Ph&Pm).
 destruct (@views_split A (inventory b p) us hs' vs' All) as (h&hs&v&vs&->&->&F&U).
 assert (D':NoDup (partK K k++u++v++vs)).
 { eapply Permutation_NoDup;[apply Permutation_app_head,Permutation_app_head;exact Pm|].
   now apply cutD. }
 destruct (@compile_board A K z o k p i u b h v us hs vs O P All F D' Z) as (w&R).
 set (G:=combined A K o k i u (h++hs) (v++vs)) in *.
 assert (Clean:forall a, In a (outside K) \/
     (exists q,In q (inventory b p++us) /\ In a (vars q)) -> b a=None).
 { intros a J; apply Clear. destruct J as [J|(q&I&X)];[auto|right].
   exists q;split;[eapply Permutation_in;[apply Permutation_sym;exact M|exact I]|auto]. }
 assert (Fresh:forall q,In q (inventory b p++us) -> ~In z (vars q)).
 { intros q I;apply Zs. eapply Permutation_in;[apply Permutation_sym;exact M|exact I]. }
 pose proof (@coherent_product A K z o k p i u b h v us hs vs w O P All F D' R
    Bound Clean Zp Fresh) as Coh.
 destruct (@stock_data A K z o k p i u b h v us hs vs c m w O P All F D'
    (Permutation_sym Ph) (Permutation_sym Pm) R Coh) as [Data Targets].
 pose proof (@exact_output A K z o k p i u b h v us hs vs w O P All F U D' Z R) as Result.
 destruct (proj1 (nd_parts _ _) D) as [_ [D0 _]].
 destruct (proj1 (nd_parts _ _) D0) as [Du [Dm _]].
 pose proof R as R0. destruct R0 as [Valid [Inj [Pat [Outer [Free Hole]]]]].
 assert (Off:forall x, In x m -> w x=None).
 { intros x X;apply Free. eapply Permutation_in;eauto. }
 assert (Value:forall x a,In x u -> mark A x=inr a ->
  exists y q, In y c /\ w x=Some y /\ b a=Some q /\ read_graph C y q).
 { intros x a X L. destruct (Bound a (proj2 (proj1 (leaves A) _ _ _ P x a X L))) as [q B].
   destruct (@payload_actual A K z o k p i u b h v hs vs w P F R x a X L q B)
     as (y&l&Y&T&Tl&Sub&_).
   exists y,q. split;[apply (Permutation_in y (Permutation_sym Ph)),in_app_iff;auto|].
   split;auto. split;auto. exists l. split;[unfold C,ambient;now rewrite shapeg|].
   apply incl_appr. intros j J. apply (Permutation_in j (Permutation_sym Pm)),in_app_iff;auto. }
 exists G,w,hs. split.
 - constructor.
   + exact (unit_tree P Du).
   + exact Data.
   + exact Inj.
   + exists stock,c,m. split;[unfold C,ambient;now rewrite shapeg|].
     split;[apply incl_appr,incl_refl|]. split;auto. intros x a X L.
     destruct (Value x a X L) as (y&?&Y&T&_);eauto.
   + destruct K as [|a f D1 g];[reflexivity|]. exists k.
     split;[unfold C,ambient;now rewrite shapeg|]. split;[apply incl_appl,incl_refl|].
     intros x a' X L. specialize (Hole x X). unfold active,hole in Hole.
     change (mark A x=inr a') in L. rewrite L in Hole. destruct (Nat.eq_dec a' z);auto.
 - split.
   + exact Value.
   + split.
     * intros x X. specialize (Hole x X). unfold active,hole in *.
       destruct (mark A x);[intuition|]. destruct (Nat.eq_dec n z);intuition congruence.
     * split;[exact Off|]. split.
       -- exact (@omitted_intro A w stock c m _ h v us hs vs S Dm F U
           (Permutation_sym Ph) (Permutation_sym Pm) Targets).
       -- split;[|exact Result].
          pose proof (Permutation_NoDup Pm Dm) as N.
          destruct (proj1 (nd_parts _ _) N) as [_ [_ Dist]].
          intro y. split.
          ++ intro Y. assert (Yc:In y c).
             { apply (Permutation_in y (Permutation_sym Ph)),in_app_iff;auto. }
             split;auto. intro W. apply (Dist y (hsubset F y (proj1 (Targets y Yc) W))).
             exact (hsubset U y Y).
          ++ intros [Yc No]. pose proof (Permutation_in y Ph Yc) as Y. apply in_app_iff in Y.
             destruct Y as [Y|Y];auto. exfalso. apply No,Targets;auto.
Qed.
