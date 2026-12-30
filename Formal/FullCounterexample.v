(* Totality, coverage and saturation do not imply (3).
   L=f(x,y), R=g(x,y,y), and the two occurrences of y in R share a vertex.
   Each pattern has a single root at its head. The common context consists
   of an isolated sprout z with one root and a constant a with two roots.
   Vertex identifiers are x=0, y=2 on the left and x=1, y=3 on the right,
   z=4, a=5, f=6, g=7. Symbols are coded by their arities.
   Each board has the chain x -> z -> head and the wire y -> a. *)
From Coq Require Import List Arith Lia Permutation.
Require Import Sharing Indexed RootMaps BlockLoads BlockStage.
Require Interface PatternBalance Reconstruction SumFamily.
Import ListNotations.
Set Implicit Arguments.

Definition rank (a:nat) := a.
Definition lab (x:nat) : nat+nat :=
 match x with
 | 0 | 1 => inr 0
 | 2 | 3 => inr 1
 | 4 => inr 2
 | 6 => inl 2
 | 7 => inl 3
 | _ => inl 0
 end.
Definition row (x:nat) :=
 match x with 6=>[0;2] | 7=>[1;3;3] | _=>[] end.
Definition count (x:nat) :=
 match x with 4 | 6 | 7=>1 | 5=>2 | _=>0 end.
Definition head (r:bool) := if r then 7 else 6.
Definition pattern_ids (r:bool) := if r then [7;1;3] else [6;0;2].
Definition ctx_ids := [4;5].
Definition pat r := Graph (pattern_ids r) lab row count.
Definition ctx := Graph ctx_ids lab row count.
Definition before r := Graph (pattern_ids r++ctx_ids) lab row count.
Definition wires (r:bool) (x:nat) :=
 match x,r with
 | 0,false | 1,true => Some 4
 | 2,false | 3,true => Some 5
 | 4,_ => Some (head r)
 | _,_ => None
 end.
Definition after r := output (before r) (wires r).
Definition pairing := [(6,7)].

Local Ltac each x H :=
 cbv [live verts Wiring.names pat ctx before pattern_ids ctx_ids app In] in H;
 repeat (match type of H with _ \/ _ => destruct H as [H|H]; [subst x|] end);
 try contradiction.
Local Ltac finite_good :=
 constructor;
 [ cbn;repeat constructor;simpl;intuition discriminate
 | intros x X;each x X; reflexivity
 | intros x y X;each x X; simpl;tauto ].
Local Ltac cases8 x := destruct x as [|[|[|[|[|[|[|[|x]]]]]]]].
Lemma pat_good r : Wiring.Good rank (pat r).
Proof. destruct r;finite_good. Qed.
Lemma ctx_good : Wiring.Good rank ctx.
Proof. finite_good. Qed.
Lemma before_good r : Wiring.Good rank (before r).
Proof. destruct r;finite_good. Qed.

Lemma legal_patterns :
 PatternBalance.from_roots (pat false) /\ PatternBalance.from_roots (pat true) /\
 (forall x a,live (pat false) x -> label (pat false) x=inr a ->
             Interface.incoming (pat false) x) /\
 SumFamily.compatible [pat false;pat true].
Proof.
 split.
 - intros x X. each x X.
   + apply Reconstruction.seed. now left.
   + eapply Reconstruction.succ_from with 6;[apply Reconstruction.seed|];now left.
   + eapply Reconstruction.succ_from with 6;[apply Reconstruction.seed;now left|now right;left].
 - split.
   + intros x X. each x X.
     * apply Reconstruction.seed. now left.
     * eapply Reconstruction.succ_from with 7;[apply Reconstruction.seed|];now left.
     * eapply Reconstruction.succ_from with 7;[apply Reconstruction.seed;now left|now right;left].
   + split.
     * intros x a X H. each x X;try discriminate;unfold Interface.incoming; simpl; tauto.
     * split; intros P Q x [<-|[<-|[]]] [<-|[<-|[]]]; intros;auto;
       exfalso;unfold live in *;simpl in *;intuition congruence.
Qed.

Lemma separate_parts r : beside (pat r) ctx (before r).
Proof.
 split;[rewrite map_id;reflexivity|]. split;intros x X;now rewrite map_id.
Qed.
Lemma increasing r x y : wires r x=Some y -> x<y.
Proof. destruct r;cases8 x;intro T;try discriminate;inversion T;lia. Qed.
Lemma rises r x y : Wiring.reaches (wires r) x y -> x<y.
Proof.
 induction 1 as [x y H|x y z H _ K];[exact (increasing _ _ H)|].
 exact (Nat.lt_trans _ _ _ (increasing _ _ H) K).
Qed.
Lemma valid_wires r : Wiring.valid (before r) (wires r).
Proof.
 split.
 - constructor.
   + intros x y T. destruct r;cases8 x; try discriminate;inversion T;subst y.
     all:split;[simpl;tauto|split;[eexists;reflexivity|simpl;tauto]].
   + intros x R. exact (Nat.lt_irrefl x (rises R)).
 - intros x. destruct r;cases8 x;vm_compute;lia.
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

Lemma routes : in_blocks ctx (wires false) (wires true) (mult pairing).
Proof. intros z Z. each z Z;vm_compute;auto. Qed.
Theorem compatible :
 operation (pat false) (pat true) ctx (before false) (before true)
                  (wires false) (wires true) pairing.
Proof.
 constructor.
 - exact (wf_from_signature (pat_good false)).
 - exact (wf_from_signature (pat_good true)).
 - exact (wf_from_signature ctx_good).
 - split;intros x;cases8 x;reflexivity.
 - apply extension_ok.
 - apply extension_ok.
 - intros x y a X Y L R. each x X;each y Y;
   try discriminate;try solve [exfalso;cbv in L,R;congruence];
   apply compare_spec;vm_compute;reflexivity.
 - exact routes.
 - intros v w. destruct (Nat.eq_dec (mult pairing v w) 0) as [H|H].
   + destruct (empty_block (before false) (before true) v w routes H) as [P Q]. lia.
   + assert (P: In (v,w) pairing).
     { apply (proj2 (count_occ_In pair_eq pairing (v,w))). unfold mult in H. lia. }
     destruct P as [P|[]]. inversion P;subst. split;apply Nat.le_refl.
Qed.

Definition total_on (D:graph) (W:board) :=
 forall s,live D s -> Wiring.sprout D s -> exists v,W s=Some v.
Definition covers (D:graph) (W:board) (y:nat) :=
 exists s,live D s /\ Wiring.sprout D s /\ W s=Some y.

Theorem all_sprouts_wired r :
 total_on (pat r) (wires r) /\ total_on ctx (wires r).
Proof.
 split;intros s X [x H];destruct r;each s X;try discriminate;eexists;reflexivity.
Qed.
Theorem onto_context r :
 forall y,live ctx y -> covers (pat r) (wires r) y.
Proof.
 intros y Y. destruct r;each y Y.
 - exists 1. split;[unfold live;simpl;tauto|]. split;[eexists|];reflexivity.
 - exists 3. split;[unfold live;simpl;tauto|]. split;[eexists|];reflexivity.
 - exists 0. split;[unfold live;simpl;tauto|]. split;[eexists|];reflexivity.
 - exists 2. split;[unfold live;simpl;tauto|]. split;[eexists|];reflexivity.
Qed.
Theorem pattern_roots_saturated r :
 forall y,rooted (pat r) y -> covers ctx (wires r) y /\
   Wiring.load (before r) (wires r) y = roots (pat r) y.
Proof.
 intros y Y. apply support_ok in Y. destruct r;destruct Y as [<-|[]];split;try reflexivity.
 all: exists 4;split;[now left|split;[eexists|];reflexivity].
Qed.

Theorem exact_products :
 verts (after false)=[6;5] /\ verts (after true)=[7;5] /\
 args (after false) 6=[6;5] /\ args (after true) 7=[7;5;5] /\
 roots (after false) 6=0 /\ roots (after true) 7=0 /\
 roots (after false) 5=1 /\ roots (after true) 5=0.
Proof. repeat split. Qed.

Definition occurrences (G:graph) :=
 flat_map (fun x=>map (fun i=>(x,i)) (seq 1 (roots G x))) (verts G).
Theorem no_occurrence_bijection (mu:nat*nat -> nat*nat) :
 ~Permutation (map mu (occurrences (after false))) (occurrences (after true)).
Proof. intro H; apply Permutation_length in H. discriminate. Qed.

Theorem no_residual : ~exists b,
 BlockStage.residual ctx (before false) (before true)
                         (wires false) (wires true) pairing b.
Proof.
 intros [b [[M N] _ _]]. destruct b as [|[v w] b].
 - specialize (M 5). discriminate.
 - specialize (N w). cbn [map count_occ snd] in N.
   destruct (Nat.eq_dec w w) as [_|F];[|contradiction].
   cases8 w;discriminate N.
Qed.
