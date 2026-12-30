(* Proposition 21. Decimal indices are zero-based. The root-edge list
   enumerates images of individual root occurrences at u. *)
From Coq Require Import List Arith Lia Bool Sorting.Permutation.
Require Import Sharing Category Sums Matching.
Import ListNotations.
Set Implicit Arguments.

Definition root_edges G f u :=
  map (ci f) (filter (fun p=>negb (kept_pin f p)) (rootrow G u)).
Definition fibre G f v := filter (fun u=>cv f u =? v) (verts G).
Definition numerical G H f :=
 forall v, In v (map (cv f) (verts G)) ->
 deg H v=Wiring.vsum (fibre G f v) (fun u=>deg G u-length (root_edges G f u)).
Definition incoming_row G u := entering G u ++ rootrow G u.
Definition kept_row G f u := filter (kept_pin f) (incoming_row G u).
Lemma root_edges_iff G f u p :
 In p (root_edges G f u) <->
 is_edge p /\ exists j,j<roots G u /\ ci f (Iroot u j)=p.
Proof.
 unfold root_edges. rewrite in_map_iff. split.
 - intros [q [<- I]]. apply filter_In in I. destruct I as [K L].
   apply root_row in K. destruct K as [i [-> J]]. split;[|eauto].
   unfold kept_pin in L; destruct (ci f (Iroot u i));[exact I|discriminate].
 - intros [E [i [I <-]]]. exists (Iroot u i). split;auto.
   apply filter_In;split;[apply root_row;eauto|].
   unfold kept_pin. destruct (ci f (Iroot u i));[auto|contradiction].
Qed.
Lemma root_edges_once G f u (U:live G u) (W:weak G f) :
 NoDup (root_edges G f u).
Proof.
 apply noDup_images.
 - apply NoDup_filter. apply row_unique. congruence.
 - intros i j A B E. apply filter_In in A,B.
   destruct (proj1 (root_row _ _ _) (proj1 A)) as [r [-> K]].
   destruct (proj1 (root_row _ _ _) (proj1 B)) as [s [-> L]].
   apply (proj1 (proj2 W));simpl;auto.
Qed.
Lemma incoming_count G u : length (incoming_row G u)=deg G u.
Proof.
 unfold incoming_row,deg,rootrow. rewrite length_app,entering_count,length_map,length_seq. lia.
Qed.
Lemma incoming_spec G u p (U:live G u) :
 In p (incoming_row G u) <-> valid G p /\ head G p=u.
Proof.
 unfold incoming_row. rewrite in_app_iff, entering_spec,root_row.
 destruct p as [x i|x i];simpl.
 - split;[intros [H|[j [H _]]];[tauto|discriminate]|tauto].
 - split;[intros [H|[j [H L]]];[tauto|inversion H;subst;auto]|].
   intros [[X L] ->]. right;eauto.
Qed.
Lemma incoming_unique G u (O:graph_ok G) : NoDup (incoming_row G u).
Proof.
 apply NoDup_app;[apply NoDup_filter,edges_unique;auto|apply row_unique;congruence|].
 intros p A B. apply entering_spec in A. apply root_row in B.
 destruct B as [i [-> _]]. exact (proj1 (proj2 A)).
Qed.
Lemma retained_count G f u :
 length (kept_row G f u) = deg G u - length (root_edges G f u).
Proof.
 unfold kept_row,root_edges. rewrite length_map, <-incoming_count.
 unfold incoming_row. rewrite filter_app,!length_app.
 assert (E:filter (kept_pin f) (entering G u) = entering G u).
 { enough (H:forall p,In p (entering G u) -> kept_pin f p=true).
   { revert H. induction (entering G u) as [|a l IH];simpl;auto. intros H.
     rewrite (H _ (or_introl eq_refl)). f_equal;apply IH;intros;apply H;auto. }
   intros p P. apply kept_pin_iff. left.
   exact (proj1 (proj2 (proj1 (entering_spec _ _ _) P))). }
 rewrite E. assert (C:forall r:list pin,
    length (filter (kept_pin f) r) + length (filter (fun p=>negb (kept_pin f p)) r) = length r).
 { induction r as [|a r IH];simpl;[auto|]. destruct (kept_pin f a);simpl;lia. }
 specialize (C (rootrow G u));lia.
Qed.
Lemma kept_head G f u p (U:In p (kept_row G f u)) : head G p=u.
Proof.
 apply filter_In in U. destruct U as [U _]. unfold incoming_row in U.
 apply in_app_iff in U. destruct U as [U|U].
 - apply entering_spec in U;tauto.
 - apply root_row in U. destruct U as [j [-> _]];auto.
Qed.
Lemma fibre_counts G f v (O:graph_ok G) :
 counts (fun p=>valid G p /\ cv f (head G p)=v /\ retained f p)
        (flat_map (kept_row G f) (fibre G f v)).
Proof.
 split.
 - apply rows_unique.
   + apply NoDup_filter;exact (once O).
   + intros x. apply NoDup_filter,incoming_unique;auto.
   + intros x y p X Y. now rewrite <-(@kept_head _ _ _ _ X),(@kept_head _ _ _ _ Y).
 - intros p. rewrite in_flat_map. split.
   + intros [u [U I]]. apply filter_In in U,I.
     destruct U as [L A],I as [J B].
     apply Nat.eqb_eq in A. apply kept_pin_iff in B.
     apply (@incoming_spec G _ p L) in J. rewrite (proj2 J). tauto.
   + intros [V [A B]]. pose proof (head_in O p V) as L.
     exists (head G p). split;apply filter_In;split;auto.
     * now apply Nat.eqb_eq.
     * apply (@incoming_spec G _ p L);auto.
     * now apply kept_pin_iff.
Qed.
Lemma fibre_total G f v :
 length (flat_map (kept_row G f) (fibre G f v)) =
 Wiring.vsum (fibre G f v) (fun u=>deg G u-length (root_edges G f u)).
Proof.
 induction (fibre G f v) as [|x l IH];simpl;auto.
 now rewrite length_app,retained_count,IH.
Qed.
Lemma incidence_counts H v (O:graph_ok H) (V:live H v) :
 counts (fun p=>valid H p /\ head H p=v) (incoming_row H v).
Proof.
 split;[now apply incoming_unique|]. intros p. exact (@incoming_spec H v p V).
Qed.
Lemma counts_length P l r (L:counts P l) (R:counts P r) : length l=length r.
Proof.
 apply Permutation_length,NoDup_Permutation;[exact (proj1 L)|exact (proj1 R)|].
 intro p;rewrite (proj2 L),(proj2 R);reflexivity.
Qed.
Theorem preservation_iff G H f (g:graph_ok G) (h:graph_ok H) (F:arrow G H f) :
 preserving G H f <-> numerical G H f.
Proof.
 split.
 - intros M v V. apply in_map_iff in V;destruct V as [x [<- X]].
   destruct (M x X) as [l [r [L [R K]]]].
   rewrite <-fibre_total,<-incoming_count.
   rewrite <- (counts_length L (fibre_counts f _ g)),
      <- (counts_length R (@incidence_counts H _ h (v_live F x X))). auto.
 - intros M x X.
   exists (flat_map (kept_row G f) (fibre G f (cv f x))),(incoming_row H (cv f x)).
   split;[apply fibre_counts;auto|]. split;[apply incidence_counts;auto;exact (v_live F x X)|].
   rewrite fibre_total,incoming_count. symmetry;apply M. now apply in_map.
Qed.
Theorem proposition21_formula G H f (g:graph_ok G) (h:graph_ok H)
 (F:arrow G H f) (W:weak G f) (M:numerical G H f)
 p (V:valid G p) (R:is_root p) (E:is_edge (ci f p)) :
 exists! d, valid G d /\ is_edge d /\ (exists a,label G (head G d)=inr a) /\ ci f d=ci f p.
Proof. exact (proposition21 g F W (proj2 (preservation_iff g h F) M) p V R E). Qed.
