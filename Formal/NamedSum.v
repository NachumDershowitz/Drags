(* A disjoint sum is the empty-board instance of product closure. *)
From Coq Require Import List Arith Permutation Lia.
Require Import Sharing ChurchRosser Indexed RootMaps.
Require Matching.
Set Implicit Arguments.
Definition nilwire := Matching.blank.
Lemma nilroots G x : roots (output G nilwire) x=roots G x.
Proof. change (roots G x-charge G Matching.blank x=roots G x).
 rewrite Matching.blank_cost;lia. Qed.
Lemma nilrooted G x : rooted (output G nilwire) x <-> rooted G x.
Proof. unfold rooted;rewrite nilroots,output_live. unfold keep,Wiring.keep,nilwire,Matching.blank;tauto. Qed.
Definition lift_empty (P:named) : named.
Proof.
 refine (@Named (output P nilwire) (name P) (output_ok (well P) (Matching.blank_valid P)) _).
 intros x y X Y. apply (distinct P);apply nilrooted;auto.
Defined.
Lemma lift_mates P Q x y : mates (lift_empty P) (lift_empty Q) x y <-> mates P Q x y.
Proof. unfold mates;cbn [graph_of name lift_empty]. rewrite !nilrooted,!nilroots. reflexivity. Qed.
Lemma nilrename P : renaming P (lift_empty P).
Proof.
 exists (fun i=>i). split; [split|reflexivity].
 - rewrite map_id. apply NoDup_Permutation;[apply (once (well P))|apply (once (well (lift_empty P)))|].
   intro x. change (live P x <-> live (output P nilwire) x). rewrite output_live.
   split;[intro X;split;[exact X|reflexivity]|tauto].
 - intros x X;split;[reflexivity|]. split; [symmetry;apply nilroots|].
   rewrite map_id. symmetry. apply Matching.blank_args.
Qed.
Lemma nil_ok D C G (M:beside D C G) (O:graph_ok G) : board_ok D C G nilwire.
Proof.
 split;auto. split;auto. split;[apply Matching.blank_valid|].
 split;[split;[intros x y X Y L;reflexivity|intros x y X Y L K;discriminate]|].
 split;intros;discriminate.
Qed.
Theorem sum_plug (D E P Q:named) C (c:graph_ok C) (s:beside D C P) (t:beside E C Q)
 (A:aligned D E) (Z:aligned P Q)
 (T:forall x y,mates P Q x y -> mates D E x y \/ (live C x /\ x=y)) :
 plug D E (lift_empty P) (lift_empty Q).
Proof.
 exists C,(graph_of P),(graph_of Q),nilwire,nilwire,(transport D E).
 constructor;auto.
 - apply nil_ok;auto;apply well.
 - apply nil_ok;auto;apply well.
 - exact (per_root A).
 - split;[intros;exact I|reflexivity].
 - split;intros x X;cbn [graph_of lift_empty] in X;apply (proj1 (nilrooted _ _)) in X.
   + destruct (proj1 Z _ X) as [y Y]. exists y;apply lift_mates;auto.
   + destruct (proj2 Z _ X) as [y Y]. exists y;apply lift_mates;auto.
 - intros x y M. apply T,lift_mates;auto.
Qed.
Theorem generated_sum eqns (D E P Q:named) C (c:graph_ok C) (s:beside D C P) (t:beside E C Q)
 (A:aligned D E) (Z:aligned P Q)
 (T:forall x y,mates P Q x y -> mates D E x y \/ (live C x /\ x=y)) :
 generated eqns D E -> generated eqns P Q.
Proof.
 intro U. eapply trans; [apply rename;exact (nilrename P)|].
 eapply trans;[|apply sym,rename;exact (nilrename Q)].
 eapply context;[exact U|exact (sum_plug c s t A Z T)].
Qed.
