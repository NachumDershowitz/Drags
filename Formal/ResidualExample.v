(* Definition 73 and Example 85. Vertex numbers are
   h=0, z1=1, z2=2, g=3, left y=4, right y=5, a=6.
   Symbols h,g,a have codes 2,1,0. Variable y has code 0.
   r=false selects the left side, r=true the right side. *)
From Coq Require Import List Arith Lia Permutation.
Require Import Sharing Indexed RootMaps ExplicitMaps Submission TermBridge.
Require Pair87 PatternBalance Reconstruction SumFamily Interface.
Import ListNotations.
Set Implicit Arguments.

Definition rank (a:nat) := a.
Definition lab (x:nat) : nat+nat :=
 match x with
 | 0 => inl 2
 | 1 => inr 1
 | 2 => inr 2
 | 3 => inl 1
 | 4 | 5 => inr 0
 | _ => inl 0
 end.
Definition row (x:nat) :=
 match x with 0=>[1;2] | 3=>[4] | _=>[] end.
Definition mult (x:nat) :=
 match x with 0=>1 | 3 | 5 | 6=>3 | _=>0 end.
Definition pattern_ids (r:bool) := if r then [5] else [3;4].
Definition ctx_ids := [0;1;2;6].
Definition pat r := Graph (pattern_ids r) lab row mult.
Definition ctx := Graph ctx_ids lab row mult.
Definition before r := Graph (pattern_ids r++ctx_ids) lab row mult.
Definition wires (r:bool) (x:nat) :=
 match x with
 | 1 | 2 => Some (if r then 5 else 3)
 | 4 => if r then None else Some 6
 | 5 => if r then Some 6 else None
 | _ => None
 end.
Definition after r := output (before r) (wires r).

Local Ltac each x H :=
 cbv [live verts Wiring.names pat ctx before pattern_ids ctx_ids app In] in H;
 repeat (match type of H with _ \/ _ => destruct H as [H|H]; [subst x|] end);
 try contradiction.
Local Ltac finite_good :=
 constructor;
 [ cbn;repeat constructor;simpl;intuition discriminate
 | intros x X;each x X; reflexivity
 | intros x y X;each x X; simpl;tauto ].
Lemma pat_good r : Wiring.Good rank (pat r).
Proof. destruct r;finite_good. Qed.
Lemma ctx_good : Wiring.Good rank ctx.
Proof. finite_good. Qed.
Lemma before_good r : Wiring.Good rank (before r).
Proof. destruct r;finite_good. Qed.

Lemma single_root r : support (pat r)=[if r then 5 else 3].
Proof. destruct r;reflexivity. Qed.
Lemma distinct_names r : forall x y, rooted (pat r) x -> rooted (pat r) y ->
 (fun _:nat=>0) x=0 -> x=y.
Proof.
 intros x y X Y _. apply support_ok in X,Y. rewrite single_root in X,Y.
 destruct X as [<-|[]],Y as [<-|[]];auto.
Qed.
Definition side r := @Named (pat r) (fun _=>0)
  (wf_from_signature (pat_good r)) (@distinct_names r).
Definition eta (_:nat) := 5.
Lemma three_roots : root_map (side false) (side true) eta.
Proof.
 split;[reflexivity|]. intros x X. apply support_ok in X.
 change (In x [3]) in X. destruct X as [<-|[]]. split;reflexivity.
Qed.

Lemma legal_patterns :
 PatternBalance.from_roots (pat false) /\ PatternBalance.from_roots (pat true) /\
 (forall x a,live (pat false) x -> label (pat false) x=inr a ->
             Interface.incoming (pat false) x) /\
 SumFamily.compatible [pat false;pat true].
Proof.
 split.
 - intros x X. each x X.
   + apply Reconstruction.seed. now left.
   + eapply Reconstruction.succ_from with 3;[apply Reconstruction.seed|];now left.
 - split.
   + intros x X. each x X. apply Reconstruction.seed. now left.
   + split.
     * intros x a X H. each x X;try discriminate. now left.
     * split; intros P Q x [<-|[<-|[]]] [<-|[<-|[]]]; intros;auto;
       exfalso;unfold live in *;simpl in *;intuition congruence.
Qed.

Lemma separate_parts r : beside (pat r) ctx (before r).
Proof.
 split;[rewrite map_id;reflexivity|]. split;intros x X;now rewrite map_id.
Qed.
Lemma increasing r x y : wires r x=Some y -> x<y.
Proof.
 destruct r;destruct x as [|[|[|[|[|[|x]]]]]];intros T;try discriminate;
 inversion T;lia.
Qed.
Lemma rises r x y : Wiring.reaches (wires r) x y -> x<y.
Proof.
 induction 1 as [x y H|x y z H _ K];[exact (increasing _ _ H)|].
 exact (Nat.lt_trans _ _ _ (increasing _ _ H) K).
Qed.
Lemma valid_wires r : Wiring.valid (before r) (wires r).
Proof.
 split.
 - constructor.
   + intros x y T. destruct r;destruct x as [|[|[|[|[|[|x]]]]]];
     try discriminate;inversion T;subst y.
     all:split;[simpl;tauto|split;[eexists;reflexivity|simpl;tauto]].
   + intros x R. exact (Nat.lt_irrefl x (rises R)).
 - intros x. destruct r;destruct x as [|[|[|[|[|[|[|x]]]]]]];vm_compute;lia.
Qed.

Lemma extension_ok r : board_ok (pat r) ctx (before r) (wires r).
Proof.
 split;[apply separate_parts|]. split;[exact (wf_from_signature (before_good r))|].
 split;[apply valid_wires|]. split.
 - split.
   + destruct r;intros x y X Y E;each x X;each y Y;try discriminate;reflexivity.
   + destruct r;intros x y X Y E U V;each x X;each y Y;
     try discriminate;apply compare_spec;vm_compute;reflexivity.
 - split.
   + destruct r;intros x y X E;each x X;try discriminate;
     inversion E;subst y;unfold live; simpl;tauto.
   + destruct r;intros x y X E;each x X;try discriminate;
     inversion E;subst y;apply support_ok;now left.
Qed.

Lemma common_operation :
 Pair87.operation (side false) (side true) ctx (before false) (before true)
                  (wires false) (wires true) eta.
Proof.
 constructor.
 - exact (wf_from_signature ctx_good).
 - apply (extension_ok false).
 - apply (extension_ok true).
 - exact (root_alignment three_roots).
 - exact (root_at three_roots).
 - split.
   + intros x y a [<-|[<-|[]]] [<-|[]] X Y;try discriminate.
     apply compare_spec;vm_compute;reflexivity.
   + intros x X. each x X;reflexivity.
Qed.

Theorem compatibility :
 compatible_context (pat false) (pat true) ctx ctx
                    (wires false) (wires true) (fun x=>x) eta.
Proof. exact (identity_context common_operation). Qed.

Definition rule : assertions :=
 fun L R mu=>L=pat false /\ R=pat true /\ mu 3=5.
Theorem ordinary_rewrite : application rank rule (after false) (after true).
Proof.
 apply separate. exists (side false),(side true),ctx,(before false),(before true),
                          (wires false),(wires true),eta.
 split.
 - apply Submission.original. exists eta. split;[exact three_roots|]. repeat split.
 - split;[exact common_operation|].
   split;[apply (pat_good false)|]. split;[apply (pat_good true)|].
   split;[apply ctx_good|]. split;[apply before_good|]. split;[apply before_good|].
   split;exists (fun x=>x). all:split;[now rewrite map_id|intros;now rewrite map_id].
Qed.

(* In particular the two incoming edges of h are both charged at the
   right y and both continue to a. The removed sprout has no output row. *)
Theorem exact_charges :
 Wiring.load (before false) (wires false) 3=2 /\
 Wiring.load (before false) (wires false) 6=1 /\
 Wiring.load (before true) (wires true) 5=2 /\
 Wiring.load (before true) (wires true) 6=2.
Proof. repeat split. Qed.

Theorem exact_products :
 verts (after false)=[3;0;6] /\ verts (after true)=[0;6] /\
 args (after false) 0=[3;3] /\ args (after false) 3=[6] /\
 args (after true) 0=[6;6] /\
 roots (after false) 0=1 /\ roots (after true) 0=1 /\
 roots (after false) 3=1 /\ roots (after false) 6=2 /\
 roots (after true) 6=1.
Proof. repeat split. Qed.

Lemma no_bijection mu :
 ~Permutation (map mu (support (after false))) (support (after true)).
Proof. intro H; apply Permutation_length in H. discriminate. Qed.

Definition occurrences (G:Sharing.graph) :=
 flat_map (fun x=>map (fun i=>(x,i)) (seq 0 (roots G x))) (verts G).
Lemma no_occurrence_bijection (mu:nat*nat -> nat*nat) :
 ~Permutation (map mu (occurrences (after false))) (occurrences (after true)).
Proof. intro H; apply Permutation_length in H. discriminate. Qed.

Theorem compatible_without_residual :
 Pair87.operation (side false) (side true) ctx (before false) (before true)
                  (wires false) (wires true) eta /\
 ~exists mu, fibre_map (after false) (after true) mu.
Proof. split;[exact common_operation|]. intros [mu [P _]]. exact (no_bijection P). Qed.
