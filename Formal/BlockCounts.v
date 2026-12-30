(* Definition 73, exact block accounting. In particular, every edge
   entering the input through a chain is counted at exactly one last
   context attachment for that vertex. *)
From Coq Require Import List Arith Bool Lia Permutation.
Require Import Wiring Sharing Sums Product Indexed Interface FiniteStages BlockLoads BlockStage BlockWitness.
Import ListNotations.
Set Implicit Arguments.

Lemma linear_paths B x z (P:ge B x z) :
 forall y, ge B x y -> ge B z y \/ ge B y z.
Proof.
 destruct P as [->|R];[now left|].
 induction R as [x z A|x t z A R IH];intros y [<-|U].
 - right;right;now apply hit.
 - destruct (split_reach U) as [a [F G]]. assert (a=z) by congruence. subst a; now left.
 - right;right;eapply hop;eauto.
 - destruct (split_reach U) as [a [F G]]. assert (a=t) by congruence. subst;apply IH;auto.
Qed.
Lemma cannot_follow B z y v (F:acyclic B) (A:B z=Some v) (D:B y=Some v) :
 ~reaches B z y.
Proof.
 intro R. destruct (split_reach R) as [a [Q G]].
 assert (a=v) by congruence. subst. apply (@F v). eapply via;[exact G|apply hit;auto].
Qed.
Lemma last_unique B x z y v (F:acyclic B) (M:B z=Some v) (N:B y=Some v)
 (X:ge B x z) (Y:ge B x y) : z=y.
Proof.
 destruct (linear_paths X Y) as [[A|A]|[A|A]];auto.
 - contradiction (@cannot_follow B z y v F M N A).
 - contradiction (@cannot_follow B y z v F N M A).
Qed.
Lemma last_exists B x v (A:reaches B x v) :
 exists z,ge B x z /\ B z=Some v.
Proof.
 induction A as [x v X|x y v X R IH].
 - exists x. split;[left|];auto.
 - destruct IH as [z [M N]]. exists z. split;[right;eapply step_ge;eauto|auto].
Qed.
Lemma vsum_pick xs x (u:nat->nat) z (D:NoDup xs) (I:In x xs)
 (J:u x=z) (K:forall y,In y xs->x<>y->u y=0) : vsum xs u=z.
Proof.
 transitivity (vsum xs (fun y=>if true && Nat.eqb x y then z else 0)).
 - apply vsum_ext. intros y Y. rewrite Bool.andb_true_l.
   destruct (Nat.eqb_spec x y) as [<-|A];auto.
 - exact (vsum_indicator x (fun _=>true) z D I).
Qed.
Lemma vsum_none xs u (H:forall y, In y xs -> u y=0) : vsum xs u=0.
Proof. rewrite <- (vsum_zero xs);apply vsum_ext;auto. Qed.
Lemma vsum_marks xs (u:nat->bool) :
 vsum xs (fun x=>if u x then 1 else 0)=length (filter u xs).
Proof.
 induction xs as [|x xs IH];simpl;auto.
 destruct (u x);simpl;lia.
Qed.
Definition visit G B z x := (x=?z) || anc G B z x.
Lemma visit_spec G B z x (A:chain_ok G B) : visit G B z x=true <-> ge B x z.
Proof. unfold visit,ge;rewrite orb_true_iff,Nat.eqb_eq,(anc_iff z x A);tauto. Qed.
Lemma count_flow G B z (A:chain_ok G B) :
 flow G B z=vsum (heads G) (fun x=>if visit G B z x then 1 else 0).
Proof.
 rewrite vsum_marks. unfold flow,Wiring.pred,load. rewrite count_direct.
 symmetry. apply partition_count.
 - intro x. now rewrite (visit_spec z x A),Nat.eqb_eq,(anc_iff z x A).
 - intro x. rewrite Nat.eqb_eq,(anc_iff z x A). intros ->;apply (free A).
Qed.

Section Last.
Context {L C G:graph} {B:board}.
Variable O:board_ok L C G B.
Variable c:graph_ok C.
Let b:=proj1 (proj1 (proj2 (proj2 O))).
Lemma into_input v z (P:live L v) (N:B z=Some v) : live C z.
Proof.
 destruct (part_cases (proj1 O) z (proj1 (typed b z N))) as [I|I];auto.
 contradiction (never_pattern v O P (proj1 (proj2 (proj2 (proj2 (proj2 O)))) _ _ I N)).
Qed.
Lemma last_debit x v (P:live L v) :
 vsum (verts C) (fun z=>if arrives B z v && visit G B z x then 1 else 0)
 =if anc G B v x then 1 else 0.
Proof.
 destruct (anc G B v x) eqn:R.
 - apply (anc_iff v x b) in R.
   destruct (last_exists R) as [z [X T]].
   apply (@vsum_pick (verts C) z _ _ (once c) (@into_input v z P T)).
   + rewrite (proj2 (arrives_spec B z v) T),(proj2 (visit_spec z x b) X);auto.
   + intros y _ N. destruct (arrives B y v && visit G B y x) eqn:A;auto.
     apply andb_true_iff in A as [U Y].
     apply arrives_spec in U. apply (visit_spec y x b) in Y.
     exfalso;apply N. exact (last_unique (free b) T U X Y).
 - apply vsum_none. intros z _. destruct (arrives B z v && visit G B z x) eqn:A;auto.
   apply andb_true_iff in A as [U Y]. apply arrives_spec in U.
   apply (visit_spec z x b) in Y. assert (M:reaches B x v) by (eapply via;[exact Y|now apply hit]).
   apply (anc_iff v x b) in M;congruence.
Qed.
Lemma wire_totals v (P:live L v) :
 vsum (verts C) (fun z=>if arrives B z v then flow G B z else 0)=load G B v.
Proof.
 transitivity (vsum (verts C) (fun z=>vsum (heads G)
    (fun x=>if arrives B z v && visit G B z x then 1 else 0))).
 - apply vsum_ext;intros z _. destruct (arrives B z v).
   + apply count_flow;auto.
   + symmetry;apply vsum_none;auto.
 - rewrite (@vsum_swap (verts C) (heads G)
    (fun z x=>if arrives B z v && visit G B z x then 1 else 0)).
   unfold load. rewrite <- vsum_marks. apply vsum_ext;intros;apply last_debit;auto.
Qed.
End Last.

Definition transpose (a:pairs) := map (fun t=>(snd t,fst t)) a.
Lemma flip_count a v w : mult (transpose a) w v=mult a v w.
Proof.
 unfold transpose,mult. induction a as [|[x y] a IH];cbn [map count_occ snd fst];auto.
 destruct (pair_eq (y,x) (w,v)) as [M|M],(pair_eq (x,y) (v,w)) as [N|N];congruence.
Qed.
Lemma flip_fst a : map fst (transpose a)=map snd a.
Proof. unfold transpose. now rewrite map_map. Qed.
Lemma flip_snd a : map snd (transpose a)=map fst a.
Proof. unfold transpose. now rewrite map_map. Qed.
Lemma exchange L R C G H B V a (O:operation L R C G H B V a) :
 operation R L C H G V B (transpose a).
Proof.
 constructor.
 - exact (right_good O).
 - exact (left_good O).
 - exact (common_good O).
 - unfold positions. rewrite flip_fst,flip_snd. destruct (pos O);auto.
 - exact (right_board O).
 - exact (left_board O).
 - intros x y t X Y T U. pose proof (choices O _ _ Y X U T).
   destruct (V x),(B y);try exact H0;apply bisim_sym;auto.
 - intros z Z. pose proof (routing O _ Z). destruct (V z),(B z);try assumption.
   now rewrite flip_count.
 - intros w v. rewrite flip_count. destruct (costs O v w);auto.
Qed.
Lemma block_rows L R C G H B V a (O:operation L R C G H B V a) v (P:live L v) :
 vsum (verts R) (block_load C G B V v)=load G B v.
Proof.
 unfold block_load.
 rewrite (@vsum_swap (verts R) (verts C) (slot G B V v)).
 rewrite <- (wire_totals (left_board O) (common_good O) v P).
 apply vsum_ext;intros z Z.
 destruct (arrives B z v) eqn:A.
 - apply arrives_spec in A. pose proof (routing O z Z) as M.
   rewrite A in M. destruct (V z) as [w|] eqn:T;[|contradiction].
   pose proof (proj2 (@locations _ _ _ (pos O) v w M)) as W.
   apply (@vsum_pick (verts R) w _ _ (once (right_good O)) W).
   + unfold slot. rewrite (proj2 (arrives_spec _ _ _) A),(proj2 (arrives_spec _ _ _) T);auto.
   + intros y _ N. unfold slot,arrives. rewrite T,(proj2 (Nat.eqb_neq _ _) N),andb_false_r;auto.
 - apply vsum_none;intros. unfold slot. now rewrite A.
Qed.
Lemma count_row R a v (r:graph_ok R)
 (T:forall x y, In (x,y) a -> live R y) :
 vsum (verts R) (mult a v)=count_occ Nat.eq_dec (map fst a) v.
Proof.
 induction a as [|[x y] a IH].
 - apply vsum_zero.
 - cbn [map count_occ fst]. specialize (IH ltac:(intros;apply T with (x:=x0);now right)).
   unfold mult in *. cbn [count_occ].
   destruct (Nat.eq_dec x v) as [->|N].
   + rewrite <- IH, <- (vsum_one y _ (once r) (T v y (or_introl eq_refl))).
     apply vsum_ext;intros w _.
     destruct (Nat.eq_dec y w),(pair_eq (v,y) (v,w));congruence.
   + rewrite <- IH. apply vsum_ext. intros w _.
     destruct (pair_eq (x,y) (v,w));congruence.
Qed.
Lemma sum_cap xs (f g:nat->nat) (H:forall n,In n xs->g n<=f n) :
 vsum xs (fun n=>f n-g n)+vsum xs g=vsum xs f.
Proof.
 induction xs as [|x l IH];simpl;auto. specialize (IH ltac:(intros;apply H;now right)).
 specialize (H x (or_introl eq_refl)). lia.
Qed.
Lemma positive_pair a x y (T:In (x,y) a) : 0<mult a x y.
Proof. apply (proj1 (count_occ_In pair_eq _ _));auto. Qed.
Lemma row_total L R a (T:positions L R a) (r:graph_ok R) v :
 vsum (verts R) (mult a v)=val L v.
Proof.
 rewrite <- (proj1 T v). apply count_row;auto.
 intros x y M. exact (proj2 (@locations _ _ _ T x y (positive_pair _ _ _ M))).
Qed.

(* Choose k individual names from each block simultaneously. *)
Fixpoint select (k:matrix) (a:pairs) : pairs :=
 match a with
 | []=>[]
 | (v,w)::l=>if mult l v w <? k v w then (v,w)::select k l else select k l
 end.
Lemma select_count k a v w : mult (select k a) v w=Nat.min (k v w) (mult a v w).
Proof.
 induction a as [|[x y] a IH].
 - change (0=Nat.min (k v w) 0). lia.
 - cbn [select]. destruct (Nat.ltb_spec (mult a x y) (k x y)) as [P|P].
   + unfold mult in *. cbn [count_occ].
     destruct (pair_eq (x,y) (v,w)) as [M|M];auto. inversion M;subst;lia.
   + unfold mult in *. cbn [count_occ].
     destruct (pair_eq (x,y) (v,w)) as [M|M];auto. inversion M;subst;lia.
Qed.
Definition residue C G B V a : matrix :=
 fun v w=>remains C G B V (mult a v w) v w.
Lemma below C G B V a v w : residue C G B V a v w<=mult a v w.
Proof. unfold residue,remains;destruct (keep B v);lia. Qed.
Lemma select_residue C G B V a v w :
 mult (select (residue C G B V a) a) v w=residue C G B V a v w.
Proof. rewrite select_count. apply Nat.min_l;apply below. Qed.
Lemma rows_left L R C G H B V a p (O:operation L R C G H B V a)
 (K:forall v w,mult p v w=residue C G B V a v w) v :
 count_occ Nat.eq_dec (map fst p) v=
  if has L v then val (output G B) v else 0.
Proof.
 assert (X:forall x y, In (x,y) p ->live L x /\ live R y).
 { intros x y I. pose proof (positive_pair _ _ _ I) as M. rewrite K in M.
   apply (@locations _ _ _ (pos O) x y). eapply Nat.lt_le_trans;[exact M|apply below]. }
 rewrite <- (count_row p v (right_good O) (fun x y T=>proj2 (X x y T))).
 transitivity (vsum (verts R) (fun w=>residue C G B V a v w)).
 { apply vsum_ext;auto. }
 destruct (has L v) eqn:D.
 - apply has_iff in D. pose proof (proj1 (whole_left (proj1 (left_board O)) _ D)) as U.
   unfold val,residue,remains.
   destruct (keep B v) eqn:E.
   + assert (A:has (output G B) v=true) by (apply has_iff,output_live;auto).
     rewrite A.
     pose proof (@sum_cap (verts R) (mult a v) (block_load C G B V v)
       (fun w _=>proj1 (costs O v w))) as R0.
     rewrite (row_total (pos O) (right_good O) v),(block_rows O v D) in R0.
     unfold val in R0. rewrite (proj2 (has_iff _ _) D) in R0.
     change (vsum (verts R) (fun n : nat => mult a v n - block_load C G B V v n)=roots G v-load G B v).
     rewrite <- (proj2 (proj2 (proj2 (whole_left (proj1 (left_board O)) _ D)))).
     lia.
   + rewrite vsum_zero. destruct (has (output G B) v) eqn:H0;auto.
     apply has_iff,output_live in H0. destruct H0;congruence.
 - apply vsum_none. intros w _. destruct (Nat.eq_dec (residue C G B V a v w) 0);auto.
   assert (Y:0<mult a v w) by (pose proof (below C G B V a v w);lia).
   pose proof (proj1 (@locations _ _ _ (pos O) v w Y)) as M.
   apply has_iff in M;congruence.
Qed.

Definition diagonal xs := map (fun x:nat=>(x,x)) xs.
Definition context_names C G := flat_map (fun x=>repeat x (val G x)) (verts C).
Lemma diagonal_fst xs : map fst (diagonal xs)=xs.
Proof. unfold diagonal. rewrite map_map;apply map_id. Qed.
Lemma diagonal_snd xs : map snd (diagonal xs)=xs.
Proof. unfold diagonal. rewrite map_map;apply map_id. Qed.
Lemma context_rows C G (c:graph_ok C) v :
 count_occ Nat.eq_dec (context_names C G) v=if has C v then val G v else 0.
Proof.
 unfold context_names,has;pose proof (once c) as N.
 induction N as [|x l X U IH];[reflexivity|].
 cbn [flat_map]. rewrite count_occ_app,IH.
 destruct (Nat.eq_dec x v) as [->|Z].
 - rewrite count_occ_repeat_eq by reflexivity.
   destruct (in_dec Nat.eq_dec v l), (in_dec Nat.eq_dec v (v::l));simpl in *;tauto || lia.
 - rewrite count_occ_repeat_neq by congruence.
   destruct (in_dec Nat.eq_dec v l), (in_dec Nat.eq_dec v (x::l));simpl in *;tauto || congruence.
Qed.
Lemma disjoint_values L C G B v (O:board_ok L C G B) :
 (if has L v then val (output G B) v else 0) +
 (if has C v then val (output G B) v else 0)=val (output G B) v.
Proof.
 destruct (has L v) eqn:X,(has C v) eqn:Y;try lia.
 - apply has_iff in X,Y;contradiction (never_pattern _ O X Y).
 - unfold val. destruct (has (output G B) v) eqn:M;auto.
   apply has_iff,wire_live in M. destruct (part_cases (proj1 O) _ (proj1 M));
    apply has_iff in H;congruence.
Qed.
Lemma fill_margin L R C G H B V a p q (O:operation L R C G H B V a)
 (K:forall v w,mult p v w=residue C G B V a v w)
 (Z:forall x, count_occ Nat.eq_dec q x=if has C x then val (output G B) x else 0) :
 numbering (output G B) (map fst p++q).
Proof.
 intro x. rewrite count_occ_app,Z,(rows_left p O K x). apply (disjoint_values x (left_board O)).
Qed.
Definition criterion C G H B V a :=
 (forall v w,residue C G B V a v w=remains C H V B (mult a v w) w v) /\
 (forall u,live C u->val (output G B) u=val (output H V) u).
Definition survivors C G B V a :=
 select (residue C G B V a) a ++ diagonal (context_names C (output G B)).

Lemma survivors_pos L R C G H B V a (O:operation L R C G H B V a)
 (T:criterion C G H B V a) :
 positions (output G B) (output H V) (survivors C G B V a).
Proof.
 unfold positions,survivors. rewrite !map_app,diagonal_fst,diagonal_snd.
 split.
 - eapply fill_margin;[exact O|apply select_residue|intro;apply context_rows,(common_good O)].
 - rewrite <- flip_fst.
   eapply fill_margin;[exact (exchange O)| |].
   + intros w v. rewrite flip_count,select_residue,(proj1 T v w).
     unfold residue. now rewrite flip_count.
   + intro x. rewrite (context_rows _ (common_good O) x).
     destruct (has C x) eqn:M;auto. apply has_iff in M;apply T;auto.
Qed.
Lemma context_trace C G v w
 (P:In (v,w) (diagonal (context_names C G))) : live C v /\ v=w.
Proof.
 apply in_map_iff in P as [x [E T]]. inversion E;subst.
 apply in_flat_map in T. destruct T as [z [U A]]. apply repeat_spec in A;subst;auto.
Qed.
Theorem build_residual L R C G H B V a (O:operation L R C G H B V a)
 (T:criterion C G H B V a) : residual C G H B V a (survivors C G B V a).
Proof.
 constructor.
 - exact (survivors_pos O T).
 - intros v w M. apply (proj2 (count_occ_In pair_eq _ _)) in M.
   apply in_app_or in M. destruct M as [M|M].
   + left. pose proof (positive_pair _ _ _ M). rewrite select_residue in H0.
     eapply Nat.lt_le_trans;[exact H0|apply below].
   + right;exact (context_trace _ _ _ _ M).
 - intros v w M. destruct (@locations _ _ _ (pos O) _ _ M) as [X Y].
   assert (Z:~In (v,w) (diagonal (context_names C (output G B)))).
   { intro U. contradiction (never_pattern _ (left_board O) X (proj1 (context_trace _ _ _ _ U))). }
   apply (proj1 (count_occ_not_In pair_eq _ _)) in Z.
   assert (E:mult (survivors C G B V a) v w=residue C G B V a v w).
   {unfold survivors,mult. rewrite count_occ_app,Z,Nat.add_0_r. apply select_residue. }
   rewrite E. split;[reflexivity|apply T].
Qed.

Lemma diagonal_count p u (P:forall y, In (u,y) p -> u=y) :
 count_occ Nat.eq_dec (map fst p) u=mult p u u.
Proof.
 unfold mult. induction p as [|[x y] p IH];auto.
 specialize (IH ltac:(intros;apply P;now right)).
 cbn [count_occ map fst]. destruct (Nat.eq_dec x u) as [E|E].
 - subst x. specialize (P y (or_introl eq_refl)). destruct (pair_eq (u,y) (u,u));congruence.
 - destruct (pair_eq (x,y) (u,u));congruence.
Qed.
Theorem check_residual L R C G H B V a p (O:operation L R C G H B V a)
 (N:residual C G H B V a p) : criterion C G H B V a.
Proof.
 split.
 - intros v w. destruct (Nat.eq_dec (mult a v w) 0) as [M|M].
   + unfold residue,remains;rewrite M;destruct (keep B v),(keep V w);auto.
   + destruct (retain_counts N v w ltac:(lia)) as [X Y]. exact (eq_trans (eq_sym X) Y).
 - intros u U.
   rewrite <- (proj1 (identified N) u), <- (proj2 (identified N) u), <- (flip_fst p).
   rewrite (@diagonal_count p u),(@diagonal_count (transpose p) u),flip_count;auto.
   + intros y I. pose proof (positive_pair _ _ _ I) as P;rewrite flip_count in P.
     destruct (@trace_back _ _ _ _ _ _ _ N y u P) as [A|[_ E]];auto.
     contradiction (never_pattern u (right_board O) (proj2 (@locations _ _ _ (pos O) y u A)) U).
   + intros y I. destruct (@trace_back _ _ _ _ _ _ _ N u y (positive_pair _ _ _ I)) as [A|[_ E]];auto.
     contradiction (never_pattern u (left_board O) (proj1 (@locations _ _ _ (pos O) u y A)) U).
Qed.
Theorem exact_residual L R C G H B V a (O:operation L R C G H B V a) :
 criterion C G H B V a <-> exists p, residual C G H B V a p.
Proof.
 split;[intro T;eexists;exact (build_residual O T)|intros [p N];exact (check_residual O N)].
Qed.

