(* Section 7.4. A uniformly bounded comparison catalogue cannot by
   itself decide joinability for an arbitrary set of rules. The signature
   here has countably many constants and no operations of positive arity. *)
From Coq Require Import List Arith.
Require Import Sharing Indexed RootMaps ExplicitMaps NamedSum BoundNames Submission
 Terms TermsForward TermBridge LiteralRule NormalClasses ClassWitness.
Require Sums BalancedLift Sig89 ChurchRosser FiniteTests Catalogue.
Import TermDrag NamedTrees ListNotations.
Set Implicit Arguments.

Definition nullary (_:nat) := 0.
Definition const_term n := op n empty.
Definition const_graph n := Graph [n] (fun _=>inl n) (fun _=>[]) (fun _=>1).
Lemma const_good n : W.Good nullary (const_graph n).
Proof.
 constructor.
 - change (NoDup [n]). repeat constructor. auto.
 - intros x X. reflexivity.
 - intros x y X Y. contradiction.
Qed.
Lemma const_tree n : encoded (const_graph n) (const_term n) n.
Proof.
 exists [n]. split.
 - apply branch with (h:=[]);try reflexivity. constructor.
 - split;[reflexivity|]. split;[exact (W.unique (const_good n))|].
   intros x [<-|[]]. unfold indicator. destruct in_dec;[auto|exfalso;apply n0;now left].
Qed.
Definition atom n := one_name (const_tree n).
Definition drop (_:nat) := 0.
Lemma drop_map n : root_map (atom n) (atom 0) drop.
Proof. split; [reflexivity|]. intros x X. split;reflexivity. Qed.

(* Every rule is a ground pair of disjoint singletons. *)
Definition ground (A:nat->Prop) : assertions :=
 fun D E eta => exists n, A n /\
   literal_rule nullary (const_term (S n)) (const_term 0) D E eta.
Lemma ranked_ground A : Sig89.ranked nullary (ground A).
Proof. intros D E (e&_&n&_&i&j&_&_&_&X&Y&_). auto. Qed.
Lemma allowed A n : A n -> instances (ground A) (atom (S n)) (atom 0).
Proof.
 intro H. apply Submission.original. exists drop. split;[apply drop_map|].
 exists n. split;[exact H|]. exists (S n),0.
 split;[apply const_tree|]. split;[apply const_tree|]. split.
 - intros x [<-|[]] [P|[]]. discriminate.
 - exact (conj (const_good (S n)) (conj (const_good 0) eq_refl)).
Qed.
Lemma fires A n : A n ->
 BalancedLift.direct (instances (ground A)) false (atom (S n)) (atom 0).
Proof.
 intro H. pose proof (root_alignment (drop_map (S n))) as M.
 destruct (@sum_plug (atom (S n)) (atom 0) (atom (S n)) (atom 0) Sums.empty
   Sums.empty_ok (beside_empty _) (beside_empty _) M M (fun x y A=>or_introl A))
   as (C&G&J&w&v&eta&V).
 exists (atom (S n)),(atom 0),(lift_empty (atom (S n))),(lift_empty (atom 0)),C,G,J,w,v,eta.
 split;[now apply allowed|]. split;[exact V|].
 split;[apply nilrename|]. split;[apply nilrename|discriminate].
Qed.

(* Even in a large extension, the left constant is still present:
   no internal vertex can be the origin of a wire. *)
Lemma source_marker A L R (H:instances (ground A) L R) :
 exists n x, A n /\ live L x /\ label L x=inl (S n).
Proof.
 induction H as [D E H|D E f _ IH Inj].
 - destruct H as (eta&_&n&T&i&j&V&_).
   exists n,i. split;auto. split;[exact (enc_in V)|].
   destruct V as (u&K&_). inversion K;auto.
 - destruct IH as (n&x&T&X&K). exists n,x. split;auto. split;[exact X|].
   change (letter f (label D x)=inl (S n)). now rewrite K.
Qed.

Lemma possible A m X Y : indexed (atom m) X ->
 BalancedLift.direct (instances (ground A)) false X Y ->
 exists n,m=S n /\ A n.
Proof.
 intros I (L&R&P&Q&C&G&H&w&v&eta&B&E&N&_).
 destruct (source_marker B) as (n&x&T&J&Lx).
 destruct (first_ok E) as (D&_&V&_).
 destruct (part_left D x J) as [Live Eq].
 assert (Survives:live P x).
 { rewrite (out1 E). apply output_live. split;[exact Live|].
   apply keep_iff. eapply W.internal_stays;[exact (W.typed (proj1 V))|].
   exists (S n). exact (eq_trans Eq Lx). }
 destruct (proj2 (proj1 (named_trans I (rename_index N))) x Survives) as [y M].
 destruct (bisim_step M) as [_ [_ [K _]]]. rewrite (out1 E) in K.
 change (inl m=label G x) in K. rewrite Eq,Lx in K.
 exists n. split;congruence.
Qed.

(* Inspect a path up to its first direct step. This argument does
   not need excluded middle or a decision procedure for the predicate. *)
Lemma first_step A m X Y : indexed (atom m) X ->
 ChurchRosser.path (named_steps (instances (ground A))) X Y ->
 indexed (atom m) Y \/ exists n,m=S n /\ A n.
Proof.
 intros I P. induction P as [X|X Y Z B P IH]; [now left|].
 apply ordinary_or_sharing in B as [J|H].
 - apply IH. exact (named_trans I J).
 - right. exact (possible I H).
Qed.
Lemma different_atoms m n : indexed (atom m) (atom n) -> m=n.
Proof.
 intro I. destruct (proj1 (proj1 I) m (or_introl eq_refl)) as [y B].
 destruct (bisim_step B) as [_ [_ [E _]]]. change (@inl nat nat m=inl n) in E.
 congruence.
Qed.

Definition query A n :=
 map_join (instances (ground A)) (atom (S n)) (atom 0) drop.

Theorem ground_join A n : query A n <-> A n.
Proof.
 unfold query. rewrite <- (join_iff _ (drop_map (S n))). split.
 - intros (P&Q&X&Y&I).
   destruct (first_step (named_refl (atom 0)) Y) as [J|(k&H&_)];[|discriminate].
   destruct (first_step (named_refl (atom (S n))) X) as [L|(k&H&T)].
   + pose proof (different_atoms (named_trans (named_trans L I) (named_sym J))).
     discriminate.
   + now injection H as ->.
 - intro H. exists (atom 0),(atom 0).
   split;[|split;[apply ChurchRosser.stay|apply named_refl]].
   apply ChurchRosser.one_step,ordinary_or_sharing. right. now apply fires.
Qed.

(* The same list of candidate codes works for every pair in this
   reduction. Some entries may not be realizable. *)
Lemma single_catalogue m :
 FiniteTests.test_catalogue (atom m)=FiniteTests.test_catalogue (atom 0).
Proof. reflexivity. Qed.
Lemma catalogue_bound m : length (FiniteTests.test_catalogue (atom m))=14.
Proof. rewrite single_catalogue. reflexivity. Qed.

Theorem constant_catalogue m q t p D k :
 Catalogue.represents (atom m) (atom 0) q k t p D ->
 Frames.groups (atom m) q ->
 In k (FiniteTests.test_catalogue (atom 0)).
Proof.
 intros (F&N&S&_&_&<- ) B.
 rewrite <- (single_catalogue m). exact (@FiniteTests.finite_tests (atom m) q t F B N S).
Qed.

(* For any numbered family of proposed recognizers, diagonalize.
   This is a statement about unrestricted sets of rules. It makes
   no claim about finite or effectively presented sets of rules. *)
Theorem diagonal (accepts:nat->nat->Prop) :
 exists A, Sig89.ranked nullary (ground A) /\
   (forall m, length (FiniteTests.test_catalogue (atom m))=14) /\
   forall e, ~ (forall n, query A n <-> accepts e n).
Proof.
 exists (fun n => ~accepts n n).
 split;[apply ranked_ground|]. split;[apply catalogue_bound|].
 intros e H. specialize (H e). rewrite ground_join in H.
 assert (U:~accepts e e) by (intro P; exact ((proj2 H P) P)).
 exact (U (proj1 H U)).
Qed.

(* Relative effective version. The parameter is a bounded simulation:
   hit e n t = true means that recognizer e accepted n by time t.
   Emit the rule c_(n+1) -> c_0 whenever hit n n t is true. Dovetailing
   these tests enumerates the rule pairs if hit is computable. The proof
   is uniform in hit, without any assumption about its universality. *)
Section Bounded.
Variable hit : nat -> nat -> nat -> bool.
Definition recognized e n := exists t, hit e n t = true.
Definition diagonal_set n := recognized n n.
Definition emit (n t:nat) : option (tree * tree) :=
 if hit n n t then Some (const_term (S n),const_term 0) else None.

Lemma enumerated_basis D E eta :
 ground diagonal_set D E eta <->
 exists n t l r, emit n t=Some (l,r) /\ literal_rule nullary l r D E eta.
Proof.
 split.
 - intros (n&[t H]&V). exists n,t,(const_term (S n)),(const_term 0).
   unfold emit. now rewrite H.
 - intros (n&t&l&r&H&V). unfold emit in H. destruct (hit n n t) eqn:J;[|discriminate].
   inversion H;subst. exists n. split;[exists t; exact J|exact V].
Qed.

Theorem enumerated_positive n :
 query diagonal_set n <-> exists t, hit n n t=true.
Proof. exact (ground_join diagonal_set n). Qed.

Theorem no_complement_recognizer e :
 ~ (forall n, ~query diagonal_set n <-> recognized e n).
Proof.
 intro H. specialize (H e). rewrite enumerated_positive in H.
 change (~recognized e e <-> recognized e e) in H.
 assert (N:~recognized e e) by (intro P; exact ((proj2 H P) P)).
 exact (N (proj1 H N)).
Qed.

(* A decision algorithm would supply a recognizer for its negative
   answers. In particular the following rules out a decider whenever
   its negative answers are recognized by one of the indexed machines. *)
Corollary no_indexed_decider (decide:nat->bool) :
 (exists e, forall n, decide n=false <-> recognized e n) ->
 ~ (forall n, decide n=true <-> query diagonal_set n).
Proof.
 intros [e D] C. apply (@no_complement_recognizer e).
 intro n. rewrite <- D, <- C. destruct (decide n);intuition discriminate.
Qed.
End Bounded.
