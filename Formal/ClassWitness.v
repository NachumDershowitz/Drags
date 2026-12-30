(* A directly irreducible representative of a reducible indexed class.
   First count the internal vertices of arbitrary applications, including
   those with independent contexts and no required residual map. *)
From Coq Require Import List Arith Lia Permutation.
Require Import Sharing Indexed RootMaps NamedSum BoundNames Submission
 Terms TermsForward TermBridge LiteralRule DecideIndexed.
Require Sums BalancedLift Pair87 ExplicitMaps Sig89.
Import TermDrag NamedTrees ListNotations.
Set Implicit Arguments.

Definition op_weight (a:nat+nat) := match a with inl _ => 1 | inr _ => 0 end.
Definition internal_count (D:Sharing.graph) :=
  Wiring.vsum (verts D) (fun x => op_weight (label D x)).

Lemma count_iso D E (H:equimorphic D E) : internal_count D=internal_count E.
Proof.
 destruct H as (f&P&K). unfold internal_count.
 rewrite <- (vsum_perm _ P),vsum_map. apply Wiring.vsum_ext.
 intros x X. now rewrite (proj1 (K x X)).
Qed.

Lemma count_product D C G w (H:board_ok D C G w) :
 internal_count (output G w)=internal_count D+internal_count C.
Proof.
 destruct H as ([P [L R]]&_&V&_).
 transitivity (internal_count G).
 - change (Wiring.vsum (filter (Wiring.keep w) (verts G))
                 (fun x=>op_weight (label G x)) = internal_count G).
   rewrite vsum_filter. apply Wiring.vsum_ext. intros x X.
   unfold Wiring.keep. destruct (w x) as [y|] eqn:T; [|reflexivity].
   destruct (Wiring.typed (proj1 V) x T) as (_&[a S]&_).
   change (label G x=inr a) in S. now rewrite S.
 - unfold internal_count. rewrite <- (vsum_perm _ P),vsum_plus, map_id.
   f_equal;apply Wiring.vsum_ext;intros x X.
   + now rewrite (proj1 (L x X)).
   + now rewrite (proj1 (R x X)).
Qed.

Lemma count_relab D f : internal_count (relab f D)=internal_count D.
Proof.
 unfold internal_count. apply Wiring.vsum_ext. intros x _.
 change (op_weight (letter f (label D x))=op_weight (label D x)).
 now destruct (label D x).
Qed.

Fixpoint op_count (t:tree) :=
 match t with spr _=>0 | op _ k=>S (ops_count k) end
with ops_count (k:forest) :=
 match k with empty=>0 | join t j=>op_count t+ops_count j end.

Lemma count_views A :
 (forall t i u, view A t i u ->
   Wiring.vsum u (fun x=>op_weight (mark A x))=op_count t) /\
 (forall f h u, views A f h u ->
   Wiring.vsum u (fun x=>op_weight (mark A x))=ops_count f).
Proof.
 apply two_ind.
 - intros x i M _. simpl. now rewrite M.
 - intros a i f h u M _ _ I. simpl. now rewrite M,I.
 - reflexivity.
 - intros t i l f h k _ I _ J. now rewrite vsum_plus,I,J.
Qed.
Lemma count_encoded G t i (T:encoded G t i) : internal_count G=op_count t.
Proof.
 destruct T as (u&H&P&_). unfold internal_count.
 rewrite <- (vsum_perm _ P). exact (proj1 (count_views _) _ _ _ H).
Qed.
Lemma count_rule ar l r L R (H:instances (literal_rule ar l r) L R) :
 internal_count L=op_count l /\ internal_count R=op_count r.
Proof.
 induction H as [L R H|L R f _ IH _].
 - destruct H as (eta&_&i&j&X&Y&_). split;eapply count_encoded;eauto.
 - cbn [relnamed graph_of]. now rewrite !count_relab.
Qed.

Theorem count_application ar l r X Y
 (A:application ar (literal_rule ar l r) X Y) :
 exists n, internal_count X=op_count l+n /\ internal_count Y=op_count r+n.
Proof.
 destruct A as (L&R&C&D&G&H&w&v&e&k&T&_&_&_&_&_&_&_&_&U&V&[K _]&P&Q).
 destruct (count_rule T) as [F J].
 exists (internal_count D).
 rewrite (count_iso P),(count_iso Q),(count_product U),(count_product V),
         (count_iso (ex_intro _ k K)),F,J. auto.
Qed.

(* The example at the beginning of Section 8, for arbitrary applications.
   The two occurrences need not use distinct wire targets. *)
Definition twice a (x:nat) := op a (join (spr x) (join (spr x) empty)).
Corollary duplicate_preserves_count ar a b x X Y
 (A:application ar (literal_rule ar (twice a x) (twice b x)) X Y) :
 internal_count X=internal_count Y.
Proof. destruct (count_application A) as (n&->&->). reflexivity. Qed.

(* Symbols 0 and 1 are constants a and b. Symbol 2 denotes binary f.
   The ground rule uses separate vertices for the two occurrences of a. *)
Definition arity (a:nat) := if Nat.eqb a 2 then 2 else 0.
Definition left_term := op 2 (join (op 0 empty) (join (op 0 empty) empty)).
Definition right_term := op 1 empty.
Definition one_rule := literal_rule arity left_term right_term.
Definition binary_graph (vs:list nat) (j:nat) :=
 Graph vs (fun x=>inl (if x =? 0 then 2 else 0))
          (fun x=>if x =? 0 then [1;j] else [])
          (fun x=>if x =? 0 then 1 else 0).
Definition spread_graph := binary_graph [0;1;2] 2.
Definition shared_graph := binary_graph [0;1] 1.
Definition target_graph := Graph [3] (fun _=>inl 1) (fun _=>[]) (fun _=>1).

Lemma spread_good : Wiring.Good arity spread_graph.
Proof.
 constructor.
 - cbn. repeat constructor; simpl; intuition discriminate.
 - intros x [<-|[<-|[<-|[]]]];reflexivity.
 - intros x y [<-|[<-|[<-|[]]]];simpl;tauto.
Qed.
Lemma shared_good : Wiring.Good arity shared_graph.
Proof.
 constructor.
 - cbn. repeat constructor; simpl; intuition discriminate.
 - intros x [<-|[<-|[]]];reflexivity.
 - intros x y [<-|[<-|[]]];simpl;tauto.
Qed.
Lemma target_good : Wiring.Good arity target_graph.
Proof.
 constructor.
 - cbn. repeat constructor; simpl; intuition discriminate.
 - intros x [<-|[]];reflexivity.
 - intros x y [<-|[]] F;contradiction.
Qed.

Lemma spread_tree : encoded spread_graph left_term 0.
Proof.
 exists [0;1;2]. split.
 - apply branch with (h:=[1;2]);try reflexivity.
   apply more with (l:=[1]) (k:=[2]).
   + apply branch with (h:=[]);try reflexivity. constructor.
   + apply more with (l:=[2]) (k:=[]);[|constructor].
     apply branch with (h:=[]);try reflexivity. constructor.
 - split;[reflexivity|]. split;[exact (Wiring.unique spread_good)|].
   intros x [<-|[<-|[<-|[]]]];reflexivity.
Qed.
Lemma target_tree : encoded target_graph right_term 3.
Proof.
 exists [3]. split.
 - apply branch with (h:=[]);try reflexivity. constructor.
 - split;[reflexivity|]. split;[exact (Wiring.unique target_good)|].
   intros x [<-|[]];reflexivity.
Qed.
Definition spread := one_name spread_tree.
Definition result := one_name target_tree.
Definition shared := @Named shared_graph (fun x=>x)
  (wf_from_signature shared_good) (fun x y _ _ p=>p).

Lemma same_class : indexed shared spread.
Proof. apply indexedb_spec. vm_compute. reflexivity. Qed.
Lemma class_changes : ~ indexed shared result.
Proof. rewrite <- indexedb_spec. vm_compute. discriminate. Qed.

Lemma switch_map : root_map spread result (fun _=>3).
Proof.
 split;[reflexivity|]. intros x H.
 rewrite (proj1 (just_head spread_tree x) H). split;reflexivity.
Qed.
Lemma legal_rule : instances one_rule spread result.
Proof.
 apply Submission.original. exists (fun _=>3). split;[exact switch_map|].
 exists 0,3. split;[exact spread_tree|]. split;[exact target_tree|].
 split;[|exact (conj spread_good (conj target_good eq_refl))].
 intros x [<-|[<-|[<-|[]]]] [Z|[]];discriminate.
Qed.
Lemma ranked_rule : Sig89.ranked arity one_rule.
Proof. intros L R (e&_&i&j&_&_&_&X&Y&_). auto. Qed.
Lemma valid_patterns L R (J:instances one_rule L R) :
 PatternBalance.from_roots L /\ PatternBalance.from_roots R /\
 (forall x a,live L x -> label L x=inr a -> Interface.incoming L x) /\
 SumFamily.compatible [(L:Sharing.graph);(R:Sharing.graph)].
Proof.
 exact (@ordinary_patterns arity left_term right_term L R ltac:(unfold good_rule;simpl;intuition congruence)
            (literal_in_ordinary J)).
Qed.

Lemma beside_empty D : beside D Sums.empty D.
Proof.
 split.
 - cbn [Sums.empty verts Wiring.names map]. now rewrite app_nil_r.
 - split.
   + intros x _. now rewrite map_id.
   + intros x X. contradiction.
Qed.

Lemma at_rule : BalancedLift.direct (instances one_rule) false spread result.
Proof.
 pose proof (ExplicitMaps.root_alignment switch_map) as M.
 destruct (@sum_plug spread result spread result Sums.empty Sums.empty_ok
   (beside_empty _) (beside_empty _) M M (fun x y A=>or_introl A))
   as (C&G&H&w&v&eta&V).
 exists spread,result,(lift_empty spread),(lift_empty result),C,G,H,w,v,eta.
 split;[exact legal_rule|]. split;[exact V|].
 split;[apply nilrename|]. split;[apply nilrename|discriminate].
Qed.

Lemma shared_direct_normal Y :
 ~BalancedLift.direct (instances one_rule) false shared Y.
Proof.
 intros (L&R&P&Q&C&G&H&w&v&eta&T&U&[f [F _]]&_).
 pose proof (count_iso (D:=shared) (ex_intro _ f F)) as A.
 rewrite (out1 U),(count_product (first_ok U)),(proj1 (count_rule T)) in A.
 change (2=3+internal_count C) in A. lia.
Qed.

(* The same statements for the original relation, even when one drops
   the residual-interface condition and allows independent contexts. *)
Lemma at_rule_unindexed : application arity one_rule spread result.
Proof.
 apply separate. exists spread,result,Sums.empty,(graph_of spread),
   (graph_of result),nilwire,nilwire,(fun _=>3).
 split;[exact legal_rule|]. split.
 - constructor.
   + apply Sums.empty_ok.
   + apply nil_ok; [apply beside_empty|apply well].
   + apply nil_ok; [apply beside_empty|apply well].
   + exact (ExplicitMaps.root_alignment switch_map).
   + exact (ExplicitMaps.root_at switch_map).
   + split;[intros;exact I|reflexivity].
 - split;[exact spread_good|]. split;[exact target_good|]. split.
   + constructor;[constructor|intros x X;contradiction|intros x y X;contradiction].
   + split;[exact spread_good|]. split;[exact target_good|].
     split;[destruct (nilrename spread) as (f&A&_);exists f;exact A|
            destruct (nilrename result) as (g&B&_);exists g;exact B].
Qed.
Lemma shared_normal_unindexed Y : ~application arity one_rule shared Y.
Proof.
 intro H. destruct (count_application H) as (n&A&_).
 change (2=3+n) in A. lia.
Qed.

Theorem normal_representative :
  (forall Y, ~ BalancedLift.direct (instances one_rule) false shared Y) /\
  indexed shared spread /\
  BalancedLift.direct (instances one_rule) false spread result /\
  ~ indexed shared result.
Proof.
 exact (conj shared_direct_normal (conj same_class (conj at_rule class_changes))).
Qed.
