(* Minimality in the original category, including the incidence data.
   Every weak colimit has the colimit as a retract. *)
Require Import ColBase.
Import ListNotations.
Set Implicit Arguments.

Section Minimal.
Context {ar:nat->nat} {J:list nat} {A:nat->graph} {D:nat->nat->cmap->Prop}
 {P H:graph} {f g:family}.
Hypotheses (U:colim ar J A D P f) (W:weak ar J A D H g).

Theorem colimit_retract :
 exists m n, med J A P f H g m /\ med J A H g P f n /\ same P (comp n m) unitmap.
Proof.
 destruct (proj2 (proj1 U) H g (proj1 W)) as [m M].
 destruct (proj2 W P f (proj1 (proj1 U))) as [n N].
 exists m,n. split;[exact M|]. split;[exact N|].
 apply (proj2 U P f);[exact (proj1 (proj1 U))| |].
 - split;[exact (compose (proj1 M) (proj1 N))|].
   intros i I. destruct (proj2 M i I) as [V T], (proj2 N i I) as [V' T'].
   split.
   + intros x X. exact (eq_trans (f_equal (cv n) (V _ X)) (V' _ X)).
   + intros p X. exact (eq_trans (f_equal (ci n) (T _ X)) (T' _ X)).
 - split;[apply identity;exact (proj1 (proj1 (proj1 (proj1 U))))|].
   intros;split;intros;reflexivity.
Qed.

Theorem weak_minimum : length (verts P)<=length (verts H).
Proof.
 destruct colimit_retract as (m&n&M&N&[V _]).
 rewrite <-(length_map (cv n) (verts H)).
 apply NoDup_incl_length;[exact (once (proj1 (proj1 (proj1 (proj1 U)))))|].
 intros x X. apply in_map_iff;exists (cv m x).
 split;[exact (V x X)|exact (v_live (proj1 M) x X)].
Qed.

(* A root sent to an edge could never map back to that root. *)
Theorem weak_incidence_minimum :
 length (edges P)<=length (edges H) /\ length (rts P)<=length (rts H).
Proof.
 destruct colimit_retract as (m&n&M&N&[_ I]).
 pose proof (proj1 (proj1 (proj1 (proj1 U)))) as o.
 split.
 - rewrite <- (length_map (ci n) (edges H)).
   apply NoDup_incl_length;[apply edges_unique;exact o|].
   intros p X. apply edges_spec in X as [V E]. apply in_map_iff;exists (ci m p).
   split;[exact (I p V)|]. apply edges_spec;split;[apply (i_valid (proj1 M));exact V|].
   destruct p;[rewrite (i_edge (proj1 M) V);exact Logic.I|contradiction].
 - rewrite <- (length_map (ci n) (rts H)).
   apply NoDup_incl_length;[apply rts_unique;exact o|].
   intros p X. apply rts_spec in X as [V E]. apply in_map_iff;exists (ci m p).
   split;[exact (I p V)|]. apply rts_spec.
   pose proof (i_valid (proj1 M) p V) as Y.
   specialize (I p V). change (ci n (ci m p)=p) in I. split;[exact Y|].
   destruct (ci m p);[|exact Logic.I]. rewrite (i_edge (proj1 N) Y) in I.
   subst p;contradiction.
Qed.
End Minimal.


Lemma finite_inverse {X Y:Type} (xs:list X) (ys:list Y) (m:X->Y) (n:Y->X)
 (L:forall x,In x xs -> n (m x)=x) (N:NoDup xs)
 (M:forall x,In x xs -> In (m x) ys) (K:length ys<=length xs) :
 forall y,In y ys -> m (n y)=y.
Proof.
 assert (I:incl (map m xs) ys).
 { intros y J;apply in_map_iff in J as [x [<- H]];apply M;auto. }
 assert (T:map n (map m xs)=xs).
 { rewrite map_map. transitivity (map (fun x=>x) xs).
   - apply map_ext_in;exact L.
   - apply map_id. }
 assert (D:NoDup (map m xs)).
 { apply (NoDup_map_inv n). rewrite T;exact N. }
 assert (P:incl ys (map m xs)).
 { apply NoDup_length_incl;[exact D|rewrite length_map;exact K|exact I]. }
 intros y J;apply P,in_map_iff in J as [x [<- H]]. rewrite L;auto.
Qed.

Lemma retract_inverse P H m n (O:graph_ok P) (M:arrow P H m) (N:arrow H P n)
 (I:same P (comp n m) unitmap)
 (V:length (verts H)<=length (verts P)) (R:length (rts H)<=length (rts P)) :
 same H (comp m n) unitmap.
Proof.
 assert (Z:forall x,live H x->cv m (cv n x)=x).
 { exact (@finite_inverse _ _ _ _ (cv m) (cv n) (proj1 I) (once O) (v_live M) V). }
 split;[exact Z|]. intros [u k|u k] J.
 - change (ci m (ci n (Iedge u k))=Iedge u k).
   pose proof (i_valid N _ J) as K. rewrite (i_edge N J) in K|-*.
   rewrite (i_edge M K),(Z u (proj1 J));reflexivity.
 - assert (L:forall p,In p (rts P)->ci n (ci m p)=p).
   { intros p K. exact (proj2 I _ (proj1 (proj1 (rts_spec _ _) K))). }
   assert (U:forall p,In p (rts P)->In (ci m p) (rts H)).
   { intros p K. specialize (L p K). apply rts_spec in K as [Y A].
     pose proof (i_valid M p Y) as F. apply rts_spec;split;[exact F|].
     destruct (ci m p);[|exact Logic.I]. rewrite (i_edge N F) in L. subst;contradiction. }
   eapply (@finite_inverse _ _ _ _ (ci m) (ci n) L (rts_unique O) U R).
   apply rts_spec;split;[exact J|exact Logic.I].
Qed.

(* Reaching the two minimum counts already enforces uniqueness. *)
Theorem weak_exactly_minimal ar J A D P H f g
 (U:colim ar J A D P f) (W:weak ar J A D H g) :
 colim ar J A D H g <->
 length (verts H)=length (verts P) /\ length (rts H)=length (rts P).
Proof.
 split.
 - intro F. pose proof (weak_minimum U W). pose proof (weak_minimum F (proj1 U)).
   pose proof (weak_incidence_minimum U W). pose proof (weak_incidence_minimum F (proj1 U)).
   split;lia.
 - intros [V R]. destruct (colimit_retract U W) as (m&n&M&N&I).
   pose proof (retract_inverse (proj1 (proj1 (proj1 (proj1 U)))) (proj1 M)
       (proj1 N) I ltac:(lia) ltac:(lia)) as [X Y].
   assert (extend:forall T k a,med J A H g T k a -> med J A P f T k (comp a m)).
   { intros T k a [B K];split;[exact (compose (proj1 M) B)|].
     intros i J0. split.
     - intros x G. exact (eq_trans (f_equal (cv a) (proj1 (proj2 M i J0) x G))
                           (proj1 (K i J0) x G)).
     - intros x G. exact (eq_trans (f_equal (ci a) (proj2 (proj2 M i J0) x G))
                           (proj2 (K i J0) x G)). }
   split;[exact W|]. intros T k a b G A0 B0.
   destruct (proj2 U _ _ _ _ G (extend _ _ _ A0) (extend _ _ _ B0)) as [V0 P0].
   split.
   + intros x J0. specialize (V0 _ (v_live (proj1 N) x J0)).
     change (cv a (cv m (cv n x)) = cv b (cv m (cv n x))) in V0.
     specialize (X x J0). change (cv m (cv n x)=x) in X. now rewrite X in V0.
   + intros p J0. specialize (P0 _ (i_valid (proj1 N) p J0)).
     change (ci a (ci m (ci n p)) = ci b (ci m (ci n p))) in P0.
     specialize (Y p J0). change (ci m (ci n p)=p) in Y. now rewrite Y in P0.
Qed.

