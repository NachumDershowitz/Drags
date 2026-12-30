(* The two applications and the two impossible crossings at the beginning
   of Section 8. right=false selects f and right=true selects g.
   split=false supplies one two-rooted constant, split=true supplies
   two singly rooted constants. *)
From Coq Require Import List Arith Lia Permutation.
Require Import Sharing Indexed RootMaps Submission Terms TermsForward
 TermBridge LiteralRule ClassWitness DecideIndexed.
Require Pair87 BalancedLift.
Import TermDrag NamedTrees ListNotations.
Set Implicit Arguments.

Definition rank (a:nat) := match a with 0=>0 | _=>2 end.
Definition head (r:bool) := if r then 3 else 0.
Definition sym (r:bool) := if r then 2 else 1.
Definition last_a (s:bool) := if s then 7 else 6.
Definition constant_ids (s:bool) := if s then [6;7] else [6].
Definition spr_ids r := [S (head r); S (S (head r))].
Definition pat_ids r := head r :: spr_ids r.
Definition pat_label r (x:nat) : nat+nat :=
 if x =? head r then inl (sym r) else inr 0.
Definition pat_edges r x := if x =? head r then spr_ids r else [].
Definition pat_roots r x := if x =? head r then 1 else 0.
Definition pattern r := Graph (pat_ids r) (pat_label r) (pat_edges r) (pat_roots r).
Definition context_roots (s:bool) := if s then 1 else 2.
Definition constants s := Graph (constant_ids s) (fun _=>inl 0) (fun _=>[])
                                     (fun _=>context_roots s).
Definition before r s := Graph (pat_ids r++constant_ids s)
 (fun x=>if x <? 6 then pat_label r x else inl 0) (pat_edges r)
 (fun x=>if x <? 6 then pat_roots r x else context_roots s).
Definition switch (r s:bool) (x:nat) :=
 match r,x with
 | false,1 | true,5 => Some 6
 | false,2 | true,4 => Some (last_a s)
 | _,_ => None
 end.
Definition children (r s:bool) :=
 if r then [last_a s;6] else [6;last_a s].
Definition after r s := Graph (head r::constant_ids s)
 (fun x=>if x =? head r then inl (sym r) else inl 0)
 (fun x=>if x =? head r then children r s else [])
 (pat_roots r).
Definition opening_rule := literal_rule rank (twice 1 0) (twice 2 0).

Local Ltac each x H :=
 cbv [live verts Wiring.names pattern before after constants pat_ids spr_ids
       head constant_ids app In] in H;
 repeat (match type of H with _ \/ _ => destruct H as [H|H]; [subst x|] end); try contradiction.

Lemma pattern_good r : Wiring.Good rank (pattern r).
Proof.
 destruct r; constructor.
 all: try (cbn; repeat constructor; simpl; intuition discriminate).
 all: try (intros x X; each x X; reflexivity).
 all: intros x y X; each x X; simpl; tauto.
Qed.
Lemma context_good s : Wiring.Good rank (constants s).
Proof.
 destruct s; constructor.
 all: try (cbn; repeat constructor; simpl; intuition discriminate).
 all: try (intros x X; each x X; reflexivity).
 all: intros x y X; each x X; simpl; tauto.
Qed.
Lemma before_good r s : Wiring.Good rank (before r s).
Proof.
 destruct r,s; constructor.
 all: try (cbn; repeat constructor; simpl; intuition discriminate).
 all: try (intros x X; each x X; reflexivity).
 all: intros x y X; each x X; simpl; tauto.
Qed.
Lemma after_good r s : Wiring.Good rank (after r s).
Proof.
 destruct r,s; constructor.
 all: try (cbn; repeat constructor; simpl; intuition discriminate).
 all: try (intros x X; each x X; reflexivity).
 all: intros x y X; each x X; simpl; tauto.
Qed.

Lemma pattern_tree r : encoded (pattern r) (twice (sym r) 0) (head r).
Proof.
 exists (pat_ids r). split.
 - apply branch with (h:=spr_ids r);try (destruct r;reflexivity).
   apply more with (l:=[S (head r)]) (k:=[S (S (head r))]).
   + constructor;destruct r;reflexivity.
   + apply more with (l:=[S (S (head r))]) (k:=[]);[|constructor].
     constructor;destruct r;reflexivity.
 - split;[reflexivity|]. split;[exact (Wiring.unique (pattern_good r))|].
   destruct r;intros x X;each x X;reflexivity.
Qed.
Definition side r := one_name (pattern_tree r).
Lemma instance_ok : instances opening_rule (side false) (side true).
Proof.
 apply Submission.original. exists (fun _=>3). split.
 - split;[reflexivity|]. intros x X.
   rewrite (proj1 (just_head (pattern_tree false) x) X). split;reflexivity.
 - exists 0,3. split;[apply (pattern_tree false)|].
   split;[apply (pattern_tree true)|].
   split;[|exact (conj (pattern_good false) (conj (pattern_good true) eq_refl))].
   intros x [<-|[<-|[<-|[]]]] [Z|[Z|[Z|[]]]];discriminate.
Qed.

Lemma side_by_side r s : beside (pattern r) (constants s) (before r s).
Proof.
 split;[rewrite map_id; reflexivity|]. split.
 - destruct r,s;intros x X;each x X;repeat split;reflexivity.
 - destruct r,s;intros x X;each x X;repeat split;reflexivity.
Qed.

Lemma valid_wires r s : Wiring.valid (before r s) (switch r s).
Proof.
 split.
 - constructor.
   + intros x y T. destruct r,s;destruct x as [|[|[|[|[|[|x]]]]]];
     try discriminate; inversion T; subst y.
     all:split;[simpl;tauto|split;[exists 0;reflexivity|simpl;tauto]].
   + intros x R. destruct (Wiring.split_reach R) as (y&H&T).
     assert (K:switch r s y=None /\ x<>y).
     { destruct r,s;destruct x as [|[|[|[|[|[|x]]]]]];
       try discriminate; inversion H; subst y. all:split;[reflexivity|discriminate]. }
     apply (proj2 K). symmetry. exact (Wiring.ge_stop (proj1 K) T).
 - intros x. destruct r,s;destruct x as [|[|[|[|[|[|[|[|x]]]]]]]];
   vm_compute; lia.
Qed.

Lemma wired_ok r s : board_ok (pattern r) (constants s) (before r s) (switch r s).
Proof.
 split;[apply side_by_side|]. split;[exact (wf_from_signature (before_good r s))|].
 split;[apply valid_wires|]. split.
 - split.
   + destruct r,s;intros x y X Y E;each x X;each y Y;try discriminate;reflexivity.
   + destruct r,s;intros x y X Y E U V;each x X;each y Y;
     try discriminate;apply compare_spec;vm_compute;reflexivity.
 - split.
   + destruct r,s;intros x y X E;each x X;try discriminate;
     inversion E;subst y;unfold live; simpl;tauto.
   + destruct r,s;intros x y X E;each x X;discriminate.
Qed.

Lemma the_two_boards s :
 Pair87.operation (side false) (side true) (constants s) (before false s) (before true s)
   (switch false s) (switch true s) (fun _=>3).
Proof.
 apply (operation_tree (pattern_tree false) (pattern_tree true)
           (wf_from_signature (context_good s)) (wired_ok false s) (wired_ok true s)).
 - destruct s;intros x X;each x X;split;reflexivity.
 - destruct s;intros x y a X Y F G;each x X; each y Y;try discriminate;
   right;eexists;eexists. all: split;[reflexivity|]. all:split;[reflexivity|].
   all: apply compare_spec;vm_compute;reflexivity.
Qed.

Lemma products r s :
 equimorphism (after r s) (output (before r s) (switch r s)) (fun x=>x).
Proof.
 destruct r,s;split;try reflexivity;
 intros x X;each x X;repeat split;reflexivity.
Qed.

Theorem same_representation s :
 application rank opening_rule (after false s) (after true s).
Proof.
 apply separate.
 exists (side false),(side true),(constants s),(before false s),(before true s),
        (switch false s),(switch true s),(fun _=>3).
 split;[apply instance_ok|]. split;[apply the_two_boards|].
 split;[apply (pattern_good false)|]. split;[apply (pattern_good true)|].
 split;[apply context_good|]. split;[apply before_good|]. split;[apply before_good|].
 split;exists (fun x=>x);apply products.
Qed.

Theorem direct_iff s t :
 application rank opening_rule (after false s) (after true t) <-> s=t.
Proof.
 split;[intro A|intros ->;apply same_representation].
 pose proof (duplicate_preserves_count A) as N.
 destruct s,t;try reflexivity;discriminate.
Qed.

(* The context roots have the same total weight at a. They do not admit
   a bijection of rooted vertices, since one side has only one such vertex. *)
Lemma context_values x y :
 live (constants false) x -> live (constants true) y ->
 bisim (constants false) (constants true) x y.
Proof.
 intros X Y; each x X; each y Y; apply compare_spec; vm_compute;reflexivity.
Qed.
Theorem context_sharing : sharing (constants false) (constants true).
Proof.
 split.
 - split.
   + intros x X. exists 6. apply context_values;auto. now left.
   + intros y Y. exists 6. apply context_values;auto. now left.
 - intros p q A.
   pose proof (A 6 6 (context_values (x:=6) (y:=6) ltac:(now left) ltac:(now left))) as X.
   pose proof (A 6 7 (context_values (x:=6) (y:=7) ltac:(now left) ltac:(now right;left))) as Y.
   change ((if p 6 then 2 else 0)+0=
           (if q 6 then 1 else 0)+((if q 7 then 1 else 0)+0)).
   rewrite <-X,<-Y. now destruct (p 6).
Qed.
Lemma contexts_no_root_map eta :
 ~ExplicitMaps.fibre_map (constants false) (constants true) eta.
Proof. intros [M _]. apply Permutation_length in M. discriminate. Qed.

(* Each product has a single exposed root. This permits us to check the
   additional residual condition and to exhibit the two crossed paths. *)
Require Import ChurchRosser.
Lemma single_name G i (U:support G=[i]) :
 forall x y, rooted G x -> rooted G y -> (fun _:nat=>0) x=0 -> x=y.
Proof.
 intros x y X Y _. apply support_ok in X,Y. rewrite U in X,Y.
 destruct X as [<-|[]],Y as [<-|[]];auto.
Qed.
Lemma after_support r s : support (after r s)=[head r].
Proof. destruct r,s;reflexivity. Qed.
Lemma output_support r s : support (output (before r s) (switch r s))=[head r].
Proof. destruct r,s;reflexivity. Qed.
Definition endpoint r s :=
 @Named (after r s) (fun _=>0) (wf_from_signature (after_good r s))
 (single_name (after_support r s)).
Definition produced r s :=
 @Named (output (before r s) (switch r s)) (fun _=>0)
 (output_ok (wf_from_signature (before_good r s)) (valid_wires r s))
 (single_name (output_support r s)).
Lemma unique_site r s x : rooted (produced r s) x <-> x=head r.
Proof.
 rewrite <-support_ok. unfold produced. cbn [graph_of].
 rewrite output_support. simpl. intuition congruence.
Qed.
Lemma site_match s : mates (produced false s) (produced true s) 0 3.
Proof.
 split;[apply unique_site;reflexivity|]. split;[apply unique_site;reflexivity|].
 destruct s;split;reflexivity.
Qed.
Lemma residual_pair s :
 Pair87.traces (side false) (side true) (constants s)
             (produced false s) (produced true s).
Proof.
 split.
 - split.
   + intros x X. rewrite (proj1 (unique_site false s x) X). exists 3. apply site_match.
   + intros y Y. rewrite (proj1 (unique_site true s y) Y). exists 0. apply site_match.
 - intros x y [X [Y _]]. left.
   rewrite (proj1 (unique_site false s x) X),(proj1 (unique_site true s y) Y).
   apply tree_pair.
Qed.
Theorem indexed_direct s :
 BalancedLift.direct (instances opening_rule) false (endpoint false s) (endpoint true s).
Proof.
 exists (side false),(side true),(produced false s),(produced true s),(constants s),
   (before false s),(before true s),(switch false s),(switch true s),(fun _=>3).
 split;[exact instance_ok|]. split.
 - exact (Pair87.pick_residual (X:=produced false s) (Y:=produced true s) (the_two_boards s) eq_refl eq_refl (residual_pair s)).
 - split;[exists (fun x=>x);split;[apply products|reflexivity]|].
   split;[exists (fun x=>x);split;[apply products|reflexivity]|discriminate].
Qed.

Lemma same_points r s t : indexed (endpoint r s) (endpoint r t).
Proof. apply indexedb_spec. destruct r,s,t;vm_compute;reflexivity. Qed.

Theorem after_change s t :
 exists Z, indexed (endpoint false s) Z /\
   BalancedLift.direct (instances opening_rule) false Z (endpoint true t).
Proof. exists (endpoint false t);split;[apply same_points|apply indexed_direct]. Qed.

Corollary indexed_direct_iff s t :
 BalancedLift.direct (instances opening_rule) false (endpoint false s) (endpoint true t)
 <-> s=t.
Proof.
 split;[|intros ->;apply indexed_direct].
 intros (L&R&P&Q&C&G&H&w&v&eta&T&U&[f [F _]]&[g [J _]]&_).
 pose proof (count_iso (D:=endpoint false s) (ex_intro _ f F)) as A.
 pose proof (count_iso (D:=endpoint true t) (ex_intro _ g J)) as B.
 destruct (count_rule T) as [X Y].
 rewrite (out1 U),(count_product (first_ok U)),X in A.
 rewrite (out2 U),(count_product (second_ok U)),Y in B.
 assert (K:internal_count (endpoint false s)=internal_count (endpoint true t))
   by now rewrite A,B.
 destruct s,t;try reflexivity;discriminate.
Qed.

Theorem modulo_path s t :
 path (named_steps (instances opening_rule)) (endpoint false s) (endpoint true t).
Proof.
 destruct (after_change s t) as [Z [I (L&R&P&Q&C&G&H&w&v&eta&T&U&F&J&_)]].
 eapply go;[left;exact I|]. apply one_step. right. exists L,R,P,Q.
 split;[exact T|]. split;[exists C,G,H,w,v,eta;exact U|auto].
Qed.
