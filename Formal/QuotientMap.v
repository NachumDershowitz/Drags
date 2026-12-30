(* Occurrence numbering in the quotient (Lemma 15). *)
From Coq Require Import List Arith Lia.
Require Import Sharing Category.
Import ListNotations.
Set Implicit Arguments.
Fixpoint before (l:list nat) (w:nat->nat) (x:nat) :=
 match l with
 | []=>0
 | y::t=>if Nat.eq_dec y x then 0 else w y + before t w x
 end.
Lemma offset_bound l w x i : In x l -> i<w x ->
 before l w x+i < weight l w.
Proof.
 induction l as [|y l IH]; simpl; [tauto|]. intros [E|A] I.
 - subst. destruct (Nat.eq_dec x x);[lia|congruence].
 - destruct (Nat.eq_dec y x); [subst;lia|]. specialize (IH A I);lia.
Qed.
Lemma offset_surj l w n : NoDup l -> n<weight l w ->
 exists x i, In x l /\ i<w x /\ before l w x+i=n.
Proof.
 intro P. revert n. induction P as [|y l N D IH]; simpl; intros n B;[lia|].
 destruct (lt_dec n (w y)) as [L|L].
 - exists y,n. destruct (Nat.eq_dec y y);simpl;auto;congruence.
 - destruct (IH (n-w y) ltac:(lia)) as [x [i [X [I E]]]].
   exists x,i. destruct (Nat.eq_dec y x); [subst;contradiction|]. repeat split;auto;lia.
Qed.
Lemma offset_inj l w x y i j : NoDup l -> In x l -> In y l -> i<w x -> j<w y ->
 before l w x+i=before l w y+j -> x=y /\ i=j.
Proof.
 induction 1 as [|a l N D IH]; simpl; [tauto|].
 destruct (Nat.eq_dec a x), (Nat.eq_dec a y);intros X Y I J E.
 - subst;split;auto;lia.
 - subst;lia.
 - subst;lia.
 - apply IH;tauto || lia.
Qed.
Definition fibre G r x := if rep G x =? r then roots G x else 0.
Definition index G x i := before (verts G) (fibre G (rep G x)) x+i.
Definition projection G : cmap :=
 (rep G,fun p=>match p with
 | Iedge u i=>Iedge (rep G u) i
 | Iroot x i=>Iroot (rep G x) (index G x i)
 end).
Lemma q_args G (g:graph_ok G) x : live G x ->
 args (normal G) (rep G x) = map (rep G) (args G x).
Proof.
 intro L. destruct (bisim_step (rep_bisim g x L)) as [_ [_ [_ R]]].
 symmetry. exact (all_map_equal (rep G) (rep G) (@rep_same G) R).
Qed.
Lemma q_label G (g:graph_ok G) x : live G x ->
 label (normal G) (rep G x) = label G x.
Proof. intro L. exact (eq_sym (proj1 (proj2 (proj2 (bisim_step (rep_bisim g x L)))))). Qed.
Lemma q_arrow G (g:graph_ok G) : arrow G (normal G) (projection G).
Proof.
 constructor.
 - intros x X. exact (rep_live g x X).
 - intros x [X _]. split;[exact (q_label g x X)|exact (q_args g x X)].
 - reflexivity.
 - intros [x i|x i] [X I].
   + split;[exact (rep_live g x X)|].
     rewrite (q_args g x X),length_map;auto.
   + split;[exact (rep_live g x X)|].
     change (index G x i < weight (verts G) (fibre G (rep G x))).
     apply offset_bound;auto. unfold fibre;now rewrite Nat.eqb_refl.
 - intros [x i|x i] [X I];[|reflexivity].
   change (nth i (args (normal G) (rep G x)) 0=rep G (nth i (args G x) 0)).
   rewrite (q_args g x X), nth_indep with (d':=rep G 0) by (rewrite length_map;auto).
   apply map_nth.
 - intros x y a X Y A B.
   change (bisim (normal G) (normal G) (rep G x) (rep G y)).
   rewrite (rep_same (sprouts_match g g x y X Y A B)).
   exact (bisim_refl (normal_ok g) _ (rep_live g _ Y)).
Qed.
Theorem lemma15 G (g:graph_ok G) :
 arrow G (normal G) (projection G) /\
 (forall x i, valid G (Iroot x i) -> is_root (ci (projection G) (Iroot x i))) /\
 (forall r j, valid (normal G) (Iroot r j) ->
  exists! p, valid G p /\ is_root p /\ ci (projection G) p = Iroot r j).
Proof.
 split; [apply q_arrow;auto|]. split;[intros;exact I|].
 intros r j [R J]. change (j<weight (verts G) (fibre G r)) in J.
 destruct (@offset_surj (verts G) (fibre G r) j (once g) J) as [x [i [X [K E]]]].
 assert (A:forall u v, v<fibre G r u -> rep G u=r /\ v<roots G u).
 { intros u v. unfold fibre. destruct (rep G u =? r) eqn:Q; [apply Nat.eqb_eq in Q;auto|lia]. }
 destruct (A _ _ K) as [T U]. exists (Iroot x i). split.
 - split;[split;auto|]. split;[exact I|].
   change (Iroot (rep G x) (index G x i)=Iroot r j). unfold index;now rewrite T,E.
 - intros [y k|y k] [[Y L] [H D]];[contradiction|].
   change (Iroot (rep G y) (index G y k)=Iroot r j) in D.
   injection D as B F. unfold index in F. rewrite B in F.
   assert (M:k<fibre G r y) by (unfold fibre;now rewrite B,Nat.eqb_refl).
   destruct (@offset_inj (verts G) (fibre G r) x y i k (once g) X Y K M ltac:(lia));congruence.
Qed.
