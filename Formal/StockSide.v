(* The product has the filled tree and exactly the unused summands. *)
From Coq Require Import Arith List Lia Sorting.Permutation.
Require Import Terms TermsForward ForestResult StockModel StockWiring
               StockTargets ValueRead.
Import TermDrag NamedTrees ListNotations.
Set Implicit Arguments.

Section Realize.
Variables (A:cells) (K:context) (z o:nat) (k:list nat) (p:tree) (i:nat)
 (u:list nat) (b:table) (h v:list nat) (us:list tree) (hs vs:list nat)
 (w:W.Board).
Hypotheses (O:view A (fill K (spr z)) o k) (P:view A p i u)
 (S:views A (kids (inventory b p ++ us)) (h++hs) (v++vs))
 (F:views A (kids (inventory b p)) h v)
 (U:views A (kids us) hs vs) (D:NoDup (partK K k++u++v++vs))
 (Z:~In z (outside K)).
Let G:=combined A K o k i u (h++hs) (v++vs).
Let t:=inst (read b) p.
Hypothesis R:program G w A K k u b z t i h (v++vs).
Lemma exact_output :
 forest_encoded (W.wired G w) (join (fill K t) (kids us))
    (W.rho G w (entry K o i)::hs).
Proof.
 pose proof (above_views K O (more P S)) as All.
 destruct R as [Valid [Inj [Pat [Outer [Free _]]]]].
 assert (E:shape G=A) by apply shapeg.
 assert (V0:forall x,In x v->w x=None) by (intros;apply Free,in_app_iff;auto).
 assert (U0:forall x,In x vs->w x=None) by (intros;apply Free,in_app_iff;auto).
 pose proof (@preserve A G w h v _ E F V0) as VF.
 pose proof (@preserve A G w hs vs _ E U U0) as VU.
 replace (map (W.rho G w) hs) with hs in VU.
 2:{ rewrite <- (map_id hs) at 1. apply map_ext_in. intros x X. symmetry.
     apply W.unchanged,U0. exact (@hsubset _ _ _ _ U x X). }
 destruct (proj1 (@graft A G w b E) _ _ _ P _ _ Pat VF) as (l&T&L).
 assert (Head:exists m,view (shape (W.wired G w)) (fill K t)
     (W.rho G w (entry K o i)) m /\
     Permutation m (filter (W.keep w) (partK K k) ++ filter (W.keep w) u ++ v)).
 { destruct K.
   - exists l. exact (conj T L).
   - destruct (one_hole (down n f c f0) z t Z) as [X Y].
     assert (O1:views (shape (W.wired G w)) (kids (inventory (hole z t)
        (fill (down n f c f0) (spr z)))) (map (W.rho G w) [i]) l).
     { rewrite Y. replace l with (l++[]) by apply app_nil_r. constructor;auto using no_trees. }
     destruct (proj1 (@graft A G w (hole z t) E) _ _ _ O [i] _ Outer O1) as (m&M&N).
     rewrite X in M. exists m;split;[exact M|].
     eapply Permutation_trans;[exact N|apply Permutation_app_head;exact L]. }
 destruct Head as (m&Main&Perm).
 eapply forest_result;[exact All|exact D|exact Valid|exact (more Main VU)|].
 rewrite !filter_app,(all_keep w _ V0),(all_keep w _ U0).
 eapply Permutation_trans; [apply Permutation_app_tail;exact Perm|]. now rewrite !app_assoc.
Qed.

(* Read a selected component both before and after the switch. *)
Lemma payload_actual x a :
 In x u -> mark A x=inr a ->
 forall t',b a=Some t' -> exists y l,
   In y h /\ w x=Some y /\ view A t' y l /\ incl l v /\
   read_graph G y t' /\ read_graph (W.wired G w) (W.rho G w x) t'.
Proof.
 intros X L q B. destruct R as [Valid [_ [[_ [Routes _]] [_ [Free _]]]]].
 assert (E:shape G=A) by apply shapeg.
 assert (I:In x (ports A b u)).
 { apply filter_In;split;auto. unfold active;now rewrite L,B. }
 destruct (assigned w Routes x I) as (y&Y&Yw).
 pose proof (proj1 (ports_read A b) _ _ _ P) as Map.
 rewrite <-Map in F.
 destruct (@get_payload A b _ _ _ w F Routes x I) as (a'&l&Y'&T&Z1).
 assert (a'=y) by congruence. subst a'. unfold payload,read in T. rewrite L,B in T.
 assert (sub:incl l (W.names G)).
 { apply incl_appr,incl_appr,incl_appl;exact Z1. }
 assert (keep:forall j,In j l->w j=None) by (intros;apply Free,in_app_iff;left;auto).
 rewrite <- E in T at 1.
 exists y,l. split;auto. split;auto. split;[now rewrite <-E|]. split;auto.
 split;[exists l;auto|].
 rewrite (@W.rho_step _ _ x y (proj1 Valid) Yw),W.unchanged by (apply keep;exact (contains T)).
 exact (unchanged_view G w l q y Valid T sub keep).
Qed.

Lemma coherent_product
 (Bound:forall a,In a (vars p) -> exists q,b a=Some q)
 (Clear:forall a, In a (outside K) \/
     (exists q,In q (inventory b p++us) /\ In a (vars q)) -> b a=None)
 (Zp:~In z (vars p)) (Zs:forall q,In q (inventory b p++us) -> ~In z (vars q)) :
 Sg.coherent G w.
Proof.
 pose proof R as Prog. destruct Prog as [Valid [_ [_ [_ [Free Hole]]]]].
 apply (@coherent G w b z i);auto.
 - exact (forest_ok (above_views K O (more P S)) D).
 - intros x a X L. change (mark A x=inr a) in L.
   change (In x (partK K k++u++v++vs)) in X.
   apply in_app_iff in X as [M|M].
   + specialize (Hole _ M). unfold active,hole in Hole. rewrite L in Hole.
     destruct (Nat.eq_dec a z);auto. rewrite Clear;[auto|left].
     pose proof (proj2 (proj1 (leaves A) _ _ _ O x a (part_sub K k x M) L)) as J.
     apply fill_names in J;simpl in J. intuition congruence.
   + apply in_app_iff in M as [M|M].
     * pose proof (proj2 (proj1 (leaves A) _ _ _ P x a M L)) as J.
       destruct (Nat.eq_dec a z);[congruence|].
       destruct (Bound a J) as [q B]. rewrite B.
       destruct (payload_actual x M L B) as (y&l&_&E&_&_&A1&A2). eauto.
     * destruct (@passive _ _ _ _ S x a M L) as (q&I&J).
       destruct (Nat.eq_dec a z);[subst;exfalso;exact (Zs _ I J)|].
       rewrite Clear;[auto|right;eauto].
Qed.
End Realize.
