(* A single input pair suffices. Allowing an injective variable renaming in
   the presentation generates exactly the same applications as taking the
   literal pair as the basis and using Submission.variant alone. *)
From Coq Require Import List Arith Lia Permutation.
Require Import Sharing Indexed RootMaps ExplicitMaps Interface FiniteStages Pair87
 BoundNames Submission Sig89 Terms TermsForward TreeIso TermBridge StockBridge.
Require QuotientBoard PatternBalance SumFamily.
Import TermDrag NamedTrees ListNotations.
Set Implicit Arguments.

Definition literal_rule (ar:nat->nat) (l r:tree) : assertions :=
 fun P Q eta => exists i j,
   encoded P l i /\ encoded Q r j /\
   (forall x,live P x -> ~ live Q x) /\
   W.Good ar P /\ W.Good ar Q /\ eta i=j.

Lemma literal_in_ordinary ar l r L K :
  instances (literal_rule ar l r) L K -> instances (ordinary_rule ar l r) L K.
Proof.
 induction 1 as [D E B|D E f _ I Inj]; [|apply Submission.variant;auto].
 destruct B as (eta&M&i&j&L&R&Dis&P&Q&F).
 apply Submission.original. exists eta;split;[exact M|].
 exists (fun x=>x),i,j. split;[auto|].
 rewrite (proj1 (no_change _) l), (proj1 (no_change _) r) by reflexivity.
 auto 8.
Qed.

Lemma relab_good ar f G : W.Good ar G -> W.Good ar (relab f G).
Proof.
 intro K. constructor;[exact (W.unique K)| |exact (W.closed K)].
 intros x X. change (length (W.exits G x)= W.degree ar (letter f (W.lbl G x))).
 rewrite (W.shape K x X). destruct (W.lbl G x);auto.
Qed.

Lemma finite_inverse (xs : list nat) (f:nat->nat) (I:forall a b,f a=f b->a=b) :
  exists g:nat->nat, forall a, In a xs -> g (f a)=a.
Proof.
 set (d:=nodup Nat.eq_dec xs).
 exists (QuotientBoard.preimage d f).
 intros x X. apply QuotientBoard.preimage_at; [|apply nodup_In;exact X].
 apply nd_image.
 - apply NoDup_nodup.
 - auto.
Qed.

(* The partial inverse matters only on the labels actually present.
   Its extension on other numbers need not satisfy any condition. *)
Lemma invert_encoding f g t P i
 (Inv:forall a,In a (vars t) -> g (f a)=a)
 (E:encoded P (inst (renamed_var f) t) i) :
 encoded (relab g P) t i /\
 (forall x, live P x -> label (relab f (relab g P)) x = label P x).
Proof.
 split.
 - pose proof (renamed_tree g E) as J.
   rewrite (proj1 (TermDrag.comp _ _)), (proj1 (no_change _) t) in J.
   + exact J.
   + intros a A. change (spr (g (f a))=spr a). now rewrite Inv.
 - intros x X. change (letter f (letter g (label P x))=label P x).
   destruct (label P x) as [|a] eqn:M; [auto|].
   destruct E as (u&V&N&_).
   pose proof (proj2 (proj1 (leaves _) _ _ _ V x a
     (Permutation_in x (Permutation_sym N) X) M)) as A.
   apply var_image in A. destruct A as [b [I [Eq|[]]]].
   change (f b=a) in Eq. subst a. simpl;now rewrite Inv.
Qed.

Lemma same_board f g P C G w
 (E:forall x,live P x->label (relab f (relab g P)) x=label P x) :
 board_ok P C G w -> board_ok (relab f (relab g P)) C G w.
Proof.
 intros [[S [A B]] J]. split;[|exact J].
 split;[exact S|]. split;[|exact B].
 intros x X. rewrite E;[apply A|];exact X.
Qed.

Lemma same_compatibility f g P Q C D w v k eta
 (EL:forall x,live P x->label (relab f (relab g P)) x=label P x)
 (ER:forall x,live Q x->label (relab f (relab g Q)) x=label Q x) :
 compatible_context P Q C D w v k eta ->
 compatible_context (relab f (relab g P)) (relab f (relab g Q)) C D w v k eta.
Proof.
 intros [A [B J]]. split; [exact A|]. split;[|exact J].
 intros x y a X Y L R. rewrite EL in L;[|exact X]. rewrite ER in R;[|exact Y].
 exact (B x y a X Y L R).
Qed.

Theorem ordinary_iff_literal ar l r X Y :
 application ar (ordinary_rule ar l r) X Y <->
 application ar (literal_rule ar l r) X Y.
Proof.
 split;intros (L&K&C&D&G&H&w&v&eta&k&R&M&PL&PR&CL&CR&UL&UR&Comp&B&V&J&U).
 - apply ordinary_variants in R.
   destruct R as (mu&N&f&i&j&Inj&P&Q&Dis&_&_&Mj).
   destruct (finite_inverse (vars l++vars r) f Inj) as [g Inv].
   destruct (invert_encoding f g l (fun a A=>Inv a (in_or_app _ _ _ (or_introl A))) P)
     as [L0 EL].
   destruct (invert_encoding f g r (fun a A=>Inv a (in_or_app _ _ _ (or_intror A))) Q)
     as [R0 ER].
   exists (relnamed f (relnamed g L)),(relnamed f (relnamed g K)),C,D,G,H,w,v,eta,k.
   split.
   + apply Submission.variant;[|exact Inj]. apply Submission.original.
     exists mu. split;[exact N|]. exists i,j.
     split;[exact L0|]. split;[exact R0|]. split;[exact Dis|].
     split;[exact (relab_good g PL)|]. split;[exact (relab_good g PR)|exact Mj].
   + split;[exact M|]. split;[exact (relab_good f (relab_good g PL))|].
     split;[exact (relab_good f (relab_good g PR))|].
     split;[exact CL|]. split;[exact CR|]. split;[exact UL|].
     split;[exact UR|]. split;[exact Comp|].
     split;[exact (@same_board f g _ _ _ _ EL B)|]. split;[exact (@same_board f g _ _ _ _ ER V)|].
     split;[exact (@same_compatibility f g _ _ _ _ _ _ _ _ EL ER J)|exact U].
 - exists L,K,C,D,G,H,w,v,eta,k. split;[exact (literal_in_ordinary R)|].
   split;[exact M|]. split;[exact PL|]. split;[exact PR|]. split;[exact CL|].
   split;[exact CR|]. split;[exact UL|]. split;[exact UR|]. split;[exact Comp|].
   split;[exact B|]. split;[exact V|]. auto.
Qed.

(* These really are term-pattern drags. Their only role for an input
   variable occurrence is as a rootless leaf on the nonvariable side. *)
Theorem ordinary_patterns ar l r L K (J:good_rule l r)
 (U:instances (ordinary_rule ar l r) L K) :
 PatternBalance.from_roots L /\ PatternBalance.from_roots K /\
 (forall x a,live L x -> label L x=inr a -> Interface.incoming L x) /\
 SumFamily.compatible [(L:Sharing.graph);(K:Sharing.graph)].
Proof.
 apply ordinary_variants in U. destruct U as (mu&_&f&i&j&_&P&Q&Dis&_).
 split;[exact (tree_generated P)|]. split;[exact (tree_generated Q)|].
 split;[exact (left_sprouts P (proj1 (preserves_rule (renamed_var f) J)))|].
 split;intros D E x [<-|[<-|[]]] [<-|[<-|[]]];intros;auto;exfalso;eauto.
 all:apply (Dis x);assumption.
Qed.

(* Definition 73(2) compares target values in the second context after
   transporting a left target through the given equimorphism. *)
Require Import StockModel.
Lemma transfer_agreement P Q C D w v k eta :
 Sg.graph_ok C -> Sg.compatible_context P Q C D w v k eta ->
 initial_agreement P Q C D w v.
Proof.
 intros O [E [B _]] x y a X Y L R i j I J.
 specialize (B x y a X Y L R).
 rewrite I,J in B. destruct B as [M T].
 exact (Sg.bisim_trans (Sg.equimorphism_rel E O i M) T).
Qed.
