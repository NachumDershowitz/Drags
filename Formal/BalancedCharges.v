(* Strict ancestors of matched targets. Only rooted inputs and vertices
   in the common context can be targets. Other origins need no bijection. *)
From Coq Require Import List Arith Lia Bool Permutation.
Require Import Wiring Sharing Sums Indexed Interface Protocol FiniteStages Balance.
Require Transport.
Import ListNotations.
Set Implicit Arguments.

Definition follows (Z:relation) (W V:board) :=
 forall x y,Z x y -> match W x,V y with
 | None,None=>True
 | Some u,Some v=>Z u v
 | _,_=>False
 end.
Lemma follows_rev Z W V (P:follows Z W V) : follows (fun y x=>Z x y) V W.
Proof.
 intros y x X. specialize (P _ _ X);destruct (W x),(V y);auto.
Qed.
Lemma follows_chain Z W V (P:follows Z W V) x t (R:reaches W x t) :
 forall y, Z x y -> exists u,reaches V y u /\ Z t u.
Proof.
 induction R as [x t M|x z t M R IH];intros y Y;specialize (P _ _ Y);
 rewrite M in P;destruct (V y) as [v|] eqn:L;try contradiction.
 - exists v;split;[constructor|];auto.
 - destruct (IH v P) as [u [U H]]. exists u;split;[eapply hop;eauto|auto].
Qed.
Definition unique_on (Z:relation) := forall x y z,Z x y -> Z x z -> y=z.
Definition lands (Z:relation) (W:board) := forall x y,W x=Some y -> exists z,Z y z.
Lemma new_acyclic Z W V (P:follows Z W V) (U:unique_on Z) (L:lands Z W) (A:acyclic V) :
 acyclic W.
Proof.
 intros x T. assert (R:exists y,Z x y).
 { assert (E:forall z,reaches W z x -> exists y,Z x y).
   { intros z E. induction E as [a b F|a b c F G H];eauto. }
   exact (E x T). }
 destruct R as [y Y]. destruct (follows_chain P T _ Y) as [z [H M]].
 rewrite (U _ _ _ Y M) in H;exact (A z H).
Qed.
Lemma matched_anc Z G H W V (P:follows Z W V) (U:unique_on Z)
 (T:unique_on (fun y x=>Z x y)) (A:chain_ok G W) (B:chain_ok H V)
 r t x y (M:Z r t) (N:Z x y) : anc G W r x=anc H V t y.
Proof.
 apply equal_booleans. rewrite !anc_iff;auto. split;intro R.
 - destruct (follows_chain P R _ N) as [z [F J]]. now rewrite (U _ _ _ M J).
 - destruct (follows_chain (follows_rev P) R _ N) as [z [F J]]. now rewrite (T _ _ _ M J).
Qed.

Definition vars_at (G:graph) x :=
 match label G x with inl _=>[] | inr a=>[a] end.
Definition demands G := flat_map (vars_at G) (heads G).
Lemma demand_occ G a : count_occ Nat.eq_dec (demands G) a=toll G a.
Proof.
 unfold demands,toll. induction (heads G) as [|x l IH];auto.
 cbn [filter flat_map]. unfold vars_at at 1.
 destruct (label G x) as [b|b];destruct tag_eq as [E|E];try discriminate.
 - exact IH.
 - simpl. destruct (Nat.eq_dec b a);simpl;congruence.
 - simpl. destruct (Nat.eq_dec b a);congruence.
Qed.
Lemma demands_equal D E (T:forall a,toll D a=toll E a) :
 Permutation (demands D) (demands E).
Proof. apply (proj2 (Permutation_count_occ Nat.eq_dec _ _)). intro a;rewrite !demand_occ;auto. Qed.
Definition contribution D G W t := length (filter (anc G W t) (heads D)).
Definition bound_at (b:nat->option nat) a :=
 match b a with None=>false|Some _=>true end.
Definition charged G W t (b:nat->option nat) a :=
 match b a with None=>false|Some v=>orb (Nat.eqb v t) (anc G W t v) end.
Lemma skips G W t x (A:chain_ok G W) (N:W x=None) : anc G W t x=false.
Proof.
 destruct (anc G W t x) eqn:H;auto. apply (anc_iff t x A) in H.
 destruct (split_reach H) as [v [E _]];congruence.
Qed.
Lemma hits G W t x u (A:chain_ok G W) (N:W x=Some u) :
 anc G W t x=orb (Nat.eqb u t) (anc G W t u).
Proof.
 apply equal_booleans. rewrite orb_true_iff,Nat.eqb_eq,!(anc_iff _ _ A).
 split;[|apply step_ge;auto]. intro H. destruct (split_reach H) as [v [F Q]].
 assert (v=u) by congruence;subst;auto.
Qed.
Definition recipe D (W b:board) :=
 forall x,live D x -> W x=match label D x with inl _=>None | inr a=>b a end.
Lemma demand_sum D G W t b (O:graph_ok D) (A:chain_ok G W) (P:recipe D W b) :
 contribution D G W t=vsum (demands D) (fun a=>if charged G W t b a then 1 else 0).
Proof.
 assert (M:forall x,In x (heads D) -> live D x) by (intros;apply incoming_live;auto).
 unfold contribution,demands. revert M. induction (heads D) as [|x l IH];auto.
 intro M. pose proof (P x (M x (or_introl eq_refl))) as X.
 specialize (IH ltac:(intros;apply M;right;auto)).
 cbn [filter flat_map]. unfold vars_at at 1. destruct (label D x) as [k|a].
 - rewrite (skips t x A X);auto.
 - cbn [app vsum]. unfold charged at 1. destruct (b a) eqn:J.
   + rewrite (hits t x A X). destruct (orb _ _);simpl;rewrite IH;reflexivity.
   + rewrite (skips t x A X);auto.
Qed.
Lemma split_load D K G W t (P:beside D K G) :
 load G W t=contribution D G W t+contribution K G W t.
Proof.
 unfold load,contribution,heads. rewrite !Transport.sum_heads,
    <- (vsum_perm _ (proj1 P)),map_id,vsum_plus.
 f_equal;apply vsum_ext;intros x X;fold args;
 [rewrite <- (proj1 (proj2 (proj2 (whole_left P x X))))|
  rewrite <- (proj1 (proj2 (proj2 (whole_right P x X))))];reflexivity.
Qed.

Definition pin D E K x y := mates D E x y \/ live K x /\ x=y.
Lemma pin_rev D E K x y : pin D E K x y -> pin E D K y x.
Proof. intros [T|[U <-]];[left;apply mate_rev|right];auto. Qed.
Lemma pin_function (D E:named) K (N:forall x,live D x-> ~live K x) : unique_on (pin D E K).
Proof.
 intros x y z [A|[A <-]] [B|[B <-]];auto.
 - exact (mate_unique A B).
 - contradiction (N _ (proj1 (proj1 A)) B).
 - contradiction (N _ (proj1 (proj1 B)) A).
Qed.
Lemma measured G H W V K D E b r t
 (U:unique_on (pin D E K)) (T:unique_on (fun y x=>pin D E K x y))
 (P:follows (pin D E K) W V) (A:chain_ok G W) (B:chain_ok H V)
 (L:beside D K G) (R:beside E K H)
 (Y:recipe D W b) (Y':recipe E V b) (N:forall a z,b a=Some z->live K z)
 (Z:forall a,toll D a=toll E a) (O:graph_ok K)
 (M:pin D E K r t) : load G W r=load H V t.
Proof.
 assert (K0:forall x,live K x -> pin D E K x x) by (intros;right;auto).
 assert (J:forall x,live K x -> anc G W r x=anc H V t x) by
   (intros x X;exact (@matched_anc _ _ _ _ _ P U T A B r t x x M (K0 x X))).
 rewrite (split_load W r L),(split_load V t R). f_equal.
 - rewrite (demand_sum r (well D) A Y),(demand_sum t (well E) B Y'),
    (vsum_perm _ (demands_equal D E Z)).
   apply vsum_ext;intros a _. unfold charged. destruct (b a) eqn:F;auto.
   pose proof (N _ _ F) as X. rewrite (J n X).
   assert (E0:(n=?r)=(n=?t)).
   { apply equal_booleans;rewrite !Nat.eqb_eq. split;intro;subst.
     - exact (U _ _ _ (K0 _ X) M).
     - exact (T _ _ _ (K0 _ X) M). }
   rewrite E0;auto.
 - unfold contribution. f_equal. apply filter_ext_in. intros x X. apply J. exact (incoming_live O x X).
Qed.
Lemma outside_charge G W r (A:chain_ok G W)
 (M:forall x,~W x=Some r) : load G W r=0.
Proof.
 assert (N:forall x,anc G W r x=false).
 { intro x. destruct (anc G W r x) eqn:H;auto. apply (anc_iff r x A) in H.
   exfalso. clear -H M. induction H;[apply (M _ H)|apply IHreaches;auto]. }
 unfold load. induction (heads G) as [|x l H];simpl;auto. rewrite N;auto.
Qed.
