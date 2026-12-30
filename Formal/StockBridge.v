(* Section 8. Ordinary term rules and the fixed-signature application
   relation. The context may contain an arbitrary number of term copies. *)
From Coq Require Import List Arith Lia Permutation.
Require Import Sharing Indexed RootMaps ExplicitMaps Interface FiniteStages Pair87
 BoundNames Submission Sig89 Terms TermsForward TreeIso TermBridge.
Require QuotientBoard.
Import TermDrag NamedTrees ListNotations.
Set Implicit Arguments.

Fixpoint arity_of (f : forest) : nat :=
 match f with empty => 0 | join _ g => S (arity_of g) end.
Fixpoint ranked (ar:nat->nat) (t:tree) : Prop :=
 match t with
 | spr _ => True
 | op a f => arity_of f = ar a /\ franked ar f
 end
with franked (ar:nat->nat) (f:forest) : Prop :=
 match f with
 | empty => True
 | join t g => ranked ar t /\ franked ar g
 end.

Lemma ranked_kids ar l : franked ar (kids l) <-> Forall (ranked ar) l.
Proof.
 induction l as [|a l IH]; simpl.
 - split;auto.
 - rewrite IH. split; [intros [H J]; constructor|inversion 1]; auto.
Qed.

Lemma arity_cat f g : arity_of (cat f g) = arity_of f + arity_of g.
Proof. induction f; simpl; auto. Qed.
Lemma ranked_cat ar f g : franked ar (cat f g) <-> franked ar f /\ franked ar g.
Proof. induction f; simpl; [tauto|rewrite IHf; tauto]. Qed.
Lemma ranked_fill ar K t u :
 ranked ar (fill K t) -> ranked ar u -> ranked ar (fill K u).
Proof.
 induction K; simpl; [tauto|]. rewrite !arity_cat, !ranked_cat. simpl. tauto.
Qed.
Lemma ranked_hole ar K t : ranked ar (fill K t) -> ranked ar t.
Proof.
 induction K; simpl; [tauto|]. rewrite ranked_cat. simpl. tauto.
Qed.
Lemma ranked_arguments ar theta :
 (forall t, ranked ar (inst theta t) -> forall x, In x (vars t) -> ranked ar (theta x)) /\
 (forall f, franked ar (finst theta f) -> forall x, In x (fvars f) -> ranked ar (theta x)).
Proof.
 apply tf_ind; simpl.
 - intros a H x [<-|[]]; assumption.
 - intros a f IH [_ H]; auto.
 - tauto.
 - intros t IH f JH [T F] x. rewrite in_app_iff. intros [I|I]; auto.
Qed.
Lemma ranked_value ar theta l x :
 ranked ar (inst theta l) -> In x (vars l) -> ranked ar (theta x).
Proof. intros T X; exact (proj1 (ranked_arguments ar theta) l T x X). Qed.
Lemma arity_inst theta f : arity_of (finst theta f) = arity_of f.
Proof. induction f; simpl; congruence. Qed.
Lemma ranked_rename ar f l : ranked ar l -> ranked ar (inst (fun x=>spr (f x)) l).
Proof.
 assert (H:(forall t, ranked ar t -> ranked ar (inst (fun x=>spr (f x)) t)) /\
           (forall g, franked ar g -> franked ar (finst (fun x=>spr (f x)) g))).
 { apply tf_ind; simpl; intros; try rewrite arity_inst; tauto. }
 apply H.
Qed.

Lemma ranked_shape ar A :
 (forall t i l, view A t i l -> ranked ar t ->
    forall x, In x l -> length (sons A x)=W.degree ar (mark A x)) /\
 (forall f h k, views A f h k -> franked ar f ->
    length h=arity_of f /\
    forall x, In x k -> length (sons A x)=W.degree ar (mark A x)).
Proof.
 apply two_ind.
 - intros x i M S _ u [<-|[]]. now rewrite M,S.
 - intros a i f h l M S F IH [Ar T].
   destruct (IH T) as [Len OK]. intros x [<-|X].
   + rewrite M,S. simpl. congruence.
   + auto.
 - simpl; tauto.
 - intros t i u f h m H J V I [T F]. destruct (I F) as [Len OK].
   split;[simpl;congruence|]. intros x X. apply in_app_iff in X. destruct X;auto.
Qed.
Lemma view_good ar A t i u : view A t i u -> NoDup u -> ranked ar t ->
 W.Good ar (graph A [i] u).
Proof.
 intros V D R. constructor;[exact D| |exact (closed_args (as_tree_graph V D))].
 exact (proj1 (ranked_shape ar A) _ _ _ V R).
Qed.
Lemma views_good ar A f h m : views A f h m -> NoDup m -> franked ar f ->
 W.Good ar (graph A h m).
Proof.
 intros V D R. constructor;[exact D| |exact (closed_args (forest_ok V D))].
 exact (proj2 (proj2 (ranked_shape ar A) _ _ _ V R)).
Qed.

(* A single ordinary pair, allowing only a simultaneous injective
   renaming of its variables. Neither side instantiates a variable. *)
Definition ordinary_rule (ar:nat->nat) (l r:tree) : assertions :=
 fun P Q eta=>exists (f:nat->nat) i j, (forall x y,f x=f y -> x=y) /\
 encoded P (inst (renamed_var f) l) i /\ encoded Q (inst (renamed_var f) r) j /\
 (forall x,live P x -> ~live Q x) /\ W.Good ar P /\ W.Good ar Q /\ eta i=j.

Lemma product_good ar G C P w i :
 W.Good ar P -> W.Good ar C -> product_data G C P w i -> W.Good ar G.
Proof.
 intros L R [U [A _]]. constructor;[exact (once A)| |exact (closed_args A)].
 intros x X. destruct (proj1 (W.either_side U x) X) as [Y|Y].
 - destruct (W.part_left U x Y) as [F E]. rewrite F,E. exact (W.shape L x Y).
 - destruct (W.part_right U x Y) as [F E]. rewrite F,E. exact (W.shape R x Y).
Qed.

Theorem ordinary_application ar l r f P Q C G H w v i j :
 (forall x y,f x=f y -> x=y) ->
 encoded P (inst (fun x=>spr (f x)) l) i ->
 encoded Q (inst (fun x=>spr (f x)) r) j ->
 (forall x,live P x -> ~live Q x) ->
 W.Good ar P -> W.Good ar Q -> W.Good ar C ->
 product_data G C P w i -> product_data H C Q v j ->
 (forall x,live C x -> (w x=None <-> v x=None)) ->
 context_agreements P Q C w v ->
 TermBridge.application ar (ordinary_rule ar l r) (W.wired G w) (W.wired H v).
Proof.
 intros Inj L R Dis p q c A B Domains Matches.
 pose proof (wf_from_signature c) as O.
 pose proof (proj1 (tree_board L G w O) A) as Left.
 pose proof (proj1 (tree_board R H v O) B) as Right.
 pose proof (operation_tree L R O Left Right Domains Matches) as Prod.
 apply TermBridge.separate.
 exists (one_name L),(one_name R),C,G,H,w,v,(fun _=>j).
 split.
 - apply Submission.original. exists (fun _=>j). split.
   + exact (root_from _ (op_align Prod) (op_map Prod)).
   + exists f,i,j. split;[exact Inj|]. split;[exact L|]. split;[exact R|].
     split;[exact Dis|]. split;[exact p|]. split;[exact q|auto].
 - split;[exact Prod|]. split;[exact p|]. split;[exact q|]. split;[exact c|].
   split;[exact (product_good p c A)|]. split;[exact (product_good q c B)|].
   split; apply QuotientBoard.equimorphic_refl.
Qed.

(* Closing the ordinary rules under variable variants changes nothing. *)
Theorem ordinary_variants ar l r D E :
 instances (ordinary_rule ar l r) D E <-> named_basis (ordinary_rule ar l r) D E.
Proof.
 split;[|apply Submission.original]. induction 1; [exact H|].
 destruct IHinstances as (eta&N&g&i&j&Inj&P&Q&Z&X&Y&J).
 exists eta; split;[exact N|]. exists (fun x=>f (g x)), i, j.
 split;[intros; apply Inj,H0;auto|].
 change (renamed_var (fun x => f (g x))) with (fun x=> inst (renamed_var f) (renamed_var g x)).
 rewrite <- !(proj1 (TermDrag.comp (renamed_var g) (renamed_var f))).
 split;[exact (renamed_tree f P)|]. split;[exact (renamed_tree f Q)|].
 split;[exact Z|]. split;[|split;[|exact J]].
 - apply fixed_within. apply admits_renaming. apply fixed_within;exact X.
 - apply fixed_within. apply admits_renaming. apply fixed_within;exact Y.
Qed.
