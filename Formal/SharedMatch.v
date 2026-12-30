(* Section 9, Coherence Completion. In the signature below 0,1,2 stand
   for f,g,a. With b=true the two arguments of f share the same g.
   With b=false both occurrences of g and both a's are separate. *)
From Coq Require Import List Arith Lia Permutation.
Require Import Sharing Indexed Terms TermsForward DecideIndexed.
Require BalancedBoard RootMaps.
Import ListNotations TermDrag NamedTrees.
Set Implicit Arguments.

Definition arity s := match s with 0=>2 | 1=>1 | _=>0 end.
Definition nodes (b:bool) := if b then [0;1;3] else [0;1;2;3;4].
Definition copies (b:bool) := if b then [5] else [5;6].
Definition part (b:bool) (l:list nat) :=
 Graph l
   (fun n=>match n with 0=>inl 0 | 1|2=>inl 1 | 3=>inr 0 | 4=>inr 1 | _=>inl 2 end)
   (fun n=>match n with 0=>if b then [1;1] else [1;2] | 1=>[3] | 2=>[4] | _=>[] end)
   (fun n=>match n with 0|5|6=>1 | _=>0 end).
Definition pattern b := part b (nodes b).
Definition context b := part b (copies b).
Definition total b := part b (nodes b ++ copies b).
Definition wires (b:bool) : board :=
 fun n=>match n with 3=>Some 5 | 4=>if b then None else Some 6 | _=>None end.
Definition product b := output (total b) (wires b).


Lemma patterns_good b : Wiring.Good arity (pattern b).
Proof.
 destruct b;constructor; try solve [cbn;repeat constructor;simpl;intuition discriminate].
 all:try solve [intros i I; simpl in I; repeat match type of I with | _ \/ _ => destruct I as [<-|I] end;try contradiction;reflexivity].
 all:intros i j I; simpl in I; repeat match type of I with | _ \/ _ => destruct I as [<-|I] end;try contradiction;simpl;intuition.
Qed.
Lemma contexts_good b : Wiring.Good arity (context b).
Proof.
 destruct b;constructor; try solve [cbn;repeat constructor;simpl;intuition discriminate].
 all:try solve [intros i I; simpl in I; repeat match type of I with | _ \/ _ => destruct I as [<-|I] end;try contradiction;reflexivity].
 all:intros i j I; simpl in I; repeat match type of I with | _ \/ _ => destruct I as [<-|I] end;try contradiction;simpl;intuition.
Qed.
Lemma total_good b : Wiring.Good arity (total b).
Proof.
 destruct b;constructor; try solve [cbn;repeat constructor;simpl;intuition discriminate].
 all:try solve [intros i I; simpl in I; repeat match type of I with | _ \/ _ => destruct I as [<-|I] end;try contradiction;reflexivity].
 all:intros i j I; simpl in I; repeat match type of I with | _ \/ _ => destruct I as [<-|I] end;try contradiction;simpl;intuition.
Qed.

Lemma wires_increase b i j : Wiring.reaches (wires b) i j -> i<j.
Proof.
 assert (K:forall s t, wires b s=Some t -> s<t).
 { intros [|[|[|[|[|s]]]]] t E;destruct b;inversion E;lia. }
 induction 1; [eauto|]. eapply Nat.lt_trans; [eauto|exact IHreaches].
Qed.

Lemma valid b : Wiring.valid (total b) (wires b).
Proof.
 split.
 - constructor.
   + intros [|[|[|[|[|i]]]]] j E;destruct b;inversion E;simpl.
     all:split;[auto 8|];split;[eexists;reflexivity|auto 8].
   + intros i Z. pose proof (wires_increase Z). lia.
 - intros [|[|[|[|[|[|[|i]]]]]]];destruct b; unfold Wiring.load,Wiring.anc; simpl;lia.
Qed.

Theorem match_board b : board_ok (pattern b) (context b) (total b) (wires b).
Proof.
 pose proof (wf_from_signature (total_good b)) as O.
 split.
 - split;[rewrite map_id;apply Permutation_refl|].
   split;intros i I;rewrite map_id;auto.
 - split;[exact O|]. split;[apply valid|]. split.
   + apply BalancedBoard.fixed_targets;[exact O|apply valid|].
     intros [|[|[|[|[|i]]]]] [|[|[|[|[|j]]]]] _ _ K;try reflexivity;discriminate.
   + split.
     * intros [|[|[|[|[|i]]]]] j _ E;destruct b;inversion E;unfold live,verts;simpl;auto.
     * destruct b;intros i j I E;unfold live,verts in I;simpl in I;
         repeat match type of I with | _ \/ _ => destruct I as [<-|I] end;try contradiction;discriminate.
Qed.

Definition named_product b := @Named (product b) (fun i=>i)
 (output_ok (wf_from_signature (total_good b)) (valid b)) (fun x y _ _ E=>E).

Theorem same_class : indexed (named_product false) (named_product true).
Proof. apply indexedb_spec. vm_compute;reflexivity. Qed.

Definition unary x := op 1 (join (spr x) empty).
Definition original x y := op 0 (join (unary x) (join (unary y) empty)).
Lemma original_pattern : encoded (pattern false) (original 0 1) 0.
Proof.
 exists [0;1;3;2;4]. split.
 - apply branch with (h:=[1;2]); try reflexivity.
   apply more with (l:=[1;3]) (k:=[2;4]).
   + apply branch with (h:=[3]); try reflexivity.
     apply more with (l:=[3]) (k:=[]); [constructor;reflexivity|constructor].
   + apply more with (l:=[2;4]) (k:=[]); [|constructor].
     apply branch with (h:=[4]); try reflexivity.
     apply more with (l:=[4]) (k:=[]); [constructor;reflexivity|constructor].
 - split;[apply perm_skip,perm_skip,perm_swap|].
   split;[exact (Wiring.unique (patterns_good false))|].
   intros i [<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
Qed.

(* The graph D in the text. *)
Definition D := Graph [0;1;5]
 (fun i => match i with 0=>inl 0 | 1=>inl 1 | _=>inl 2 end)
 (fun i => match i with 0=>[1;1] | 1=>[5] | _=>[] end)
 (fun i => match i with 0=>1 | _=>0 end).

Theorem shared_match :
 board_ok (pattern true) (context true) (total true) (wires true) /\
 equimorphic D (product true).
Proof.
 split; [apply match_board|]. exists (fun i=>i).
 split;[apply Permutation_refl|].
 intros i [<-|[<-|[<-|[]]]];repeat split;reflexivity.
Qed.

Lemma two_nodes L x y i (P:encoded L (original x y) i) :
 exists u v, live L u /\ live L v /\ u<>v /\
 label L u=inl 1 /\ label L v=inl 1.
Proof.
 destruct P as [l [A [N [M _]]]].
 pose proof (Permutation_NoDup (Permutation_sym N) M) as B.
 inversion A;subst.
 match goal with
 | U:views _ (join _ _) _ _ |- _ => inversion U;subst;clear U
 end.
 match goal with
 | U:views _ (join _ _) _ _ |- _ => inversion U;subst;clear U
 end.
 match goal with
 | U:view _ (unary x) ?u ?k,V:view _ (unary y) ?v ?j |- _ =>
     exists u,v; pose proof (contains U) as H;pose proof (contains V) as K
 end.
 split;[apply (Permutation_in _ N);right;apply in_or_app;auto|].
 split;[apply (Permutation_in _ N);right;apply in_or_app;right;apply in_or_app;auto|].
 split.
 - intro E;subst. inversion B;subst.
   match goal with
    | J:NoDup (_ ++ _) |- _ => apply nd_parts in J;destruct J as [_ [_ S]];apply (S _ H);apply in_or_app;auto
   end.
 - split.
   + match goal with U:view _ (unary x) _ _ |- _=>inversion U;assumption end.
   + match goal with U:view _ (unary y) _ _ |- _=>inversion U;assumption end.
Qed.

(* A g vertex of the pattern survives in the product, and the graph D
   has just one such vertex. This argument covers any vertex numbering,
   variable renaming, context and valid board. *)
Lemma only_g L C G w h (B:board_ok L C G w)
 (E:equimorphism D (output G w) h) i (I:live L i) (K:label L i=inl 1) :
 i=h 1.
Proof.
 destruct B as [U [_ [V _]]].
 destruct (part_left U i I) as [J H].
 assert (Alive:live (output G w) i).
 { apply output_live. split;[exact J|]. apply keep_iff.
   apply (Wiring.internal_stays (Wiring.typed (proj1 V))).
   exists 1. change (label G i=inl 1). congruence. }
 destruct E as [N F].
 apply (Permutation_in _ (Permutation_sym N)) in Alive.
 apply in_map_iff in Alive. destruct Alive as (j&Q&T).
 pose proof (proj1 (F j T)) as Lbl. rewrite Q in Lbl.
 change (label D j=label G i) in Lbl. rewrite H,K in Lbl.
 destruct T as [<-|[<-|[<-|[]]]];try discriminate;congruence.
Qed.

Theorem no_original_match L x y i C G w
 (P:encoded L (original x y) i) (B:board_ok L C G w) :
 ~ equimorphic D (output G w).
Proof.
 intros [h E]. destruct (two_nodes P) as (u&v&U&V&N&F&K).
 apply N. rewrite (only_g B E u U F),(only_g B E v V K); reflexivity.
Qed.

Lemma D_good : Wiring.Good arity D.
Proof.
 constructor.
 - cbn; repeat constructor;simpl;intuition discriminate.
 - intros i [<-|[<-|[<-|[]]]];reflexivity.
 - intros i j [<-|[<-|[<-|[]]]];simpl;intuition.
Qed.
Definition named_D := @Named D (fun i=>i) (wf_from_signature D_good)
 (fun x y _ _ E=>E).

Theorem original_instance_shares_D : indexed (named_product false) named_D.
Proof. apply indexedb_spec. vm_compute; reflexivity. Qed.
