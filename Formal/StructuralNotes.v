(* Elementary observations on raw outdegree, dangling edges, root
   support, and products. Ordered edges are counted with repetitions. *)
From Coq Require Import List Arith Lia.
Require Import Wiring Sharing Sums Product.
Import ListNotations.
Set Implicit Arguments.

Definition over_symbols (S:list nat) (D:Sharing.graph) :=
 forall x f, live D x -> label D x=inl f -> In f S.
Definition max_arity (ar:nat->nat) S := fold_right Nat.max 0 (map ar S).
Lemma arity_bound ar S f : In f S -> ar f <= max_arity ar S.
Proof.
 induction S as [|a S IH];[contradiction|].
 intros [<-|K];simpl;[apply Nat.le_max_l|].
 eapply Nat.le_trans;[apply IH;exact K|apply Nat.le_max_r].
Qed.

(* Every literal representation of a star must have the same number
   of outgoing edges at its center. *)
Lemma outdegree_bound ar S G (A:Good ar G) (B:over_symbols S G) x :
 live G x -> length (args G x) <= max_arity ar S.
Proof.
 intro X. unfold args. rewrite (shape A _ X).
 destruct (lbl G x) as [f|v] eqn:L;[apply arity_bound;exact (B x f X L)|apply Nat.le_0_l].
Qed.
Theorem missing_degree ar S :
 exists n, forall G, Good ar G -> over_symbols S G ->
   forall x, live G x -> length (args G x) <> n.
Proof.
 exists (Datatypes.S (max_arity ar S)). intros G A B x X.
 pose proof (outdegree_bound A B x X). lia.
Qed.

(* An exit in a wired product is redirected to a surviving vertex
   at the very same index. *)
Theorem no_dangling ar G w x i y (A:Good ar G) (B:Wiring.valid G w)
 (X:live (output G w) x) (Y:nth_error (args G x) i=Some y) :
 nth_error (args (output G w) x) i=Some (resolve G w y) /\
 live (output G w) (resolve G w y).
Proof.
 split.
 - change (nth_error (map (resolve G w) (args G x)) i=Some (resolve G w y)).
   now rewrite nth_error_map,Y.
 - apply rho_in;[exact (proj1 B)|].
   apply (closed A x y);[exact (proj1 (proj1 (output_live G w x) X))|].
   exact (nth_error_In _ _ Y).
Qed.

Lemma roots_only_lost ar G w x (A:Good ar G) (B:Wiring.valid G w)
 (X:live (output G w) x) :
 live G x /\ roots (output G w) x <= roots G x.
Proof.
 destruct (proj1 (wire_live G w x) X) as [I N]. split;[exact I|].
 unfold roots,output. rewrite (proj2 (final_counts x A B N)). lia.
Qed.

(* Remark 55, for any compatible sum, including overlapping inputs. *)
Theorem sum_as_product ar D E S (A:Good ar S) :
 union D E S <-> product ar D E idle_board S.
Proof.
 split.
 - intro J. split;auto. exists S. split;auto. split;auto.
   split;[intros x y E0;discriminate|]. split;[apply valid_idle;auto|].
   apply data_sym,data_same,idle;auto.
 - intros [_ (T&B&[P [Q K]]&_&_&L)].
   assert (T0:same_data T S).
   { eapply data_trans;[|exact L]. apply data_same,idle;auto. }
   pose proof (data_part (wf_from_signature B) (wf_from_signature A) T0) as U.
   split;[exact (part_chain P U)|]. split;[exact (part_chain Q U)|].
   intro x. rewrite <- (proj1 T0 x). apply K.
Qed.
