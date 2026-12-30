(* Section 8 in the fixed-signature, unindexed rewriting relation.
   No residual root-map or sharing step is required of either product. *)
From Coq Require Import List Arith Lia Permutation.
Require Import Sharing Indexed RootMaps ExplicitMaps Interface FiniteStages Pair87
 BoundNames Submission Sig89 Terms TermsForward TreeIso.
Require TermTransport Fresh Independent SumFamily.
Import TermDrag NamedTrees ListNotations.
Set Implicit Arguments.

(* The product of a one-root tree and a context. *)
Lemma just_head P t i (V:encoded P t i) x : rooted P x <-> x=i.
Proof.
 pose proof (enc_in V) as J. destruct V as [l [T [N [B M]]]].
 split.
 - intros [X H]. unfold roots in H. rewrite (M x X) in H. unfold indicator in H.
   destruct in_dec;[simpl in i0;intuition congruence|lia].
 - intros ->. split;auto. unfold roots;rewrite M;auto. unfold indicator.
   destruct in_dec;[lia|exfalso;apply n;now left].
Qed.
Lemma one_head P t i (V:encoded P t i) : roots P i=1.
Proof.
 pose proof (enc_in V) as J. destruct V as [l [T [N [B M]]]].
 unfold roots;rewrite M;auto. unfold indicator. destruct in_dec;[auto|exfalso;apply n;now left].
Qed.
Lemma tree_board P t i (V:encoded P t i) C G W (K:graph_ok C) :
 product_data G C P W i <-> board_ok P C G W.
Proof.
 split.
 - intros [A [B [D [R [S [T [U [L M]]]]]]]].
   split.
   + apply (exact_sum (tree_ok V) K B);auto.
     * intros x X. destruct (Wiring.part_left A _ X) as [N Y].
       split;[apply (Wiring.either_side A);auto|]. split;[now symmetry|]. split;[now symmetry|symmetry;apply R;auto].
     * intros x X. destruct (Wiring.part_right A _ X) as [N Y].
       split;[apply (Wiring.either_side A);auto|]. split;[now symmetry|]. split;[now symmetry|symmetry;apply S;auto].
     * intros x;apply (Wiring.either_side A).
   + split;auto. split;auto. split;auto. split;auto.
     intros x y X Y. apply (just_head V);auto. now apply (M x y).
 - intros [A [B [T [U [L M]]]]].
   split.
   + constructor.
     * intros x. split;[apply (part_cases A)|].
       intros [X|X];[exact (proj1 (part_left A x X))|exact (proj1 (part_right A x X))].
     * intros x X. destruct (whole_left A x X) as [_ [J [Y _]]]. split;now symmetry.
     * intros x X. destruct (whole_right A x X) as [_ [J [Y _]]]. split;now symmetry.
   + split;auto. split;[exact (Interface.separate A B)|].
     split;[intros x X;symmetry;apply (whole_left A x X)|].
     split;[intros x X;symmetry;apply (whole_right A x X)|].
     split;auto. split;auto. split;auto.
     intros x y X Y. apply (just_head V). now apply (M x y).
Qed.

(* Any simultaneous variable variant remains an instance of the schema. *)
Definition renamed_var (f:nat->nat) := fun x=>spr (f x).
Lemma relabel_view G f :
 (forall t i l,view (shape G) t i l ->
     view (shape (relab f G)) (inst (renamed_var f) t) i l) /\
 (forall g h k,views (shape G) g h k ->
     views (shape (relab f G)) (finst (renamed_var f) g) h k).
Proof.
 apply two_ind.
 - intros x i M S. apply leaf;auto. change (letter f (mark (shape G) i)=inr (f x)). now rewrite M.
 - intros a i g h k M S T IH. apply (branch i (h:=h));auto.
   change (letter f (mark (shape G) i)=inl a). now rewrite M.
 - constructor.
 - intros;constructor;auto.
Qed.
Lemma renamed_tree f G t i (V:encoded G t i) :
 encoded (relab f G) (inst (renamed_var f) t) i.
Proof.
 destruct V as [l [H K]]. exists l. split;[apply (proj1 (relabel_view _ _) _ _ _ H)|exact K].
Qed.
Lemma renamed_specialization f l r d (I:forall a b,f a=f b->a=b) (Sp:specializes l r d) :
 specializes l r (fun x=>inst (renamed_var f) (d x)).
Proof.
 destruct Sp as [g [J [A B]]]. exists (fun x=>f (g x)). split;[intros;apply J,I;auto|].
 split;[intros x X;now rewrite A|].
 intros x y X Y K. apply var_image in K. destruct K as [z [Z [L|[]]]].
 apply I in L. subst z. exact (B x y X Y Z).
Qed.
Definition schema (ar:nat->nat) (l r:tree) : assertions :=
 fun P Q eta=>exists d i j, specializes l r d /\
 encoded P (inst d l) i /\ encoded Q (inst d r) j /\
 (forall x,live P x -> ~ live Q x) /\ Wiring.Good ar P /\ Wiring.Good ar Q /\ eta i=j.

Theorem variants_in_schema ar l r D E :
 instances (schema ar l r) D E <-> named_basis (schema ar l r) D E.
Proof.
 split;[|apply Submission.original]. induction 1;[exact H|].
 destruct IHinstances as [eta [N [d [i [j [Sp [P [Q [Z [X [Y J]]]]]]]]]]].
 exists eta;split;[exact N|]. exists (fun x=>inst (renamed_var f) (d x)),i,j.
 split;[exact (renamed_specialization f H0 Sp)|]. rewrite <- ! (proj1 (TermDrag.comp d (renamed_var f))).
 split;[exact (renamed_tree f P)|]. split;[exact (renamed_tree f Q)|].
 split;[exact Z|]. split;[|split;[|exact J]].
 - apply fixed_within. apply admits_renaming. apply fixed_within;exact X.
 - apply fixed_within. apply admits_renaming. apply fixed_within;exact Y.
Qed.

(* Unindexed rewrite relations for any rule set in the signature.
   The first uses a common context and the second allows distinct names. *)
Definition common_application ar (R:assertions) (X Y:Sharing.graph) :=
 exists L K C G H W V eta,
  instances R L K /\ operation L K C G H W V eta /\
  Wiring.Good ar L /\ Wiring.Good ar K /\ Wiring.Good ar C /\
  Wiring.Good ar G /\ Wiring.Good ar H /\
  equimorphic X (output G W) /\ equimorphic Y (output H V).
Definition application ar (R:assertions) (X Y:Sharing.graph) :=
 exists L K C D G H W V eta k,
  instances R L K /\ root_map L K eta /\
  Wiring.Good ar L /\ Wiring.Good ar K /\ Wiring.Good ar C /\ Wiring.Good ar D /\
  Wiring.Good ar G /\ Wiring.Good ar H /\ SumFamily.compatible [C;D] /\
  board_ok L C G W /\ board_ok K D H V /\ compatible_context L K C D W V k eta /\
  equimorphic X (output G W) /\ equimorphic Y (output H V).

Lemma identity_context L K C G H W V eta (A:operation L K C G H W V eta) :
 compatible_context L K C C W V (fun x=>x) eta.
Proof.
 split;[split;[now rewrite map_id|intros;now rewrite map_id]|].
 destruct (op_compat A) as [B S]. split;[|split;auto].
 - intros x y a X Y T U. specialize (B x y a X Y T U). unfold extends_choice in B.
   destruct (W x),(V y);auto. exact (conj (proj1 (bisim_step B)) B).
 - intros x y X Y. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (op_right A))))) x y X Y)).
Qed.
Lemma separate ar R X Y : common_application ar R X Y -> application ar R X Y.
Proof.
 intros [L [K [C [G [H [W [V [eta [Rule [A [P [Q [T [U [Z F]]]]]]]]]]]]]]].
 exists L,K,C,C,G,H,W,V,eta,(fun x=>x).
 split;[exact Rule|]. split;[exact (root_from eta (op_align A) (op_map A))|].
 split;auto. split;auto. split;auto. split;auto. split;auto. split;auto.
 split;[apply Independent.compatible_self|]. split;[exact (op_left A)|].
 split;[exact (op_right A)|]. split;[exact (identity_context A)|exact F].
Qed.

Lemma well_typed ar G (O:graph_ok G) (A:within (fixed_signature ar) G) :
 Wiring.Good ar G.
Proof.
 constructor;[exact (once O)| |exact (closed_args O)].
 intros x X. specialize (A x X). unfold label in A. destruct (Wiring.lbl G x);exact A.
Qed.
Lemma pattern_signature ar (D C G:Sharing.graph) W X (O:graph_ok D) (K:graph_ok C)
 (B:board_ok D C G W) (M:equimorphic X (output G W)) (F:Wiring.Good ar X) :
 Wiring.Good ar D /\ Wiring.Good ar C /\ Wiring.Good ar G.
Proof.
 destruct B as [J [R [U _]]]. destruct M as [i A].
 assert (Y:within (fixed_signature ar) (output G W)).
 { intros y Z. destruct (TermTransport.preimage_live A y Z) as [x [L <-]].
   destruct (proj2 A _ L) as [P [_ N]]. rewrite <-P,<-N,length_map.
   pose proof (Wiring.shape F x L) as E. unfold label;destruct (Wiring.lbl X x);exact E. }
 pose proof (proj1 (output_signature _ R U) Y) as T.
 destruct (proj1 (beside_signature _ J) T) as [Z Z'].
 split;[exact (well_typed O Z)|]. split;[exact (well_typed K Z')|exact (well_typed R T)].
Qed.

Definition one_name G t i (E:encoded G t i) : named.
Proof.
 refine (@Named G (fun _=>0) (tree_ok E) _).
 intros x y X Y _. now rewrite (proj1 (just_head E x) X),(proj1 (just_head E y) Y).
Defined.
Lemma tree_pair P Q s t i j (L:encoded P s i) (K:encoded Q t j) :
 mates (one_name L) (one_name K) i j.
Proof.
 split;[apply (proj2 (just_head L i));auto|]. split;[apply (proj2 (just_head K j));auto|].
 split;[auto|]. exact (eq_trans (one_head L) (eq_sym (one_head K))).
Qed.
Lemma operation_tree P Q C G H W V s t i j
 (L:encoded P s i) (K:encoded Q t j) (O:graph_ok C)
 (A:board_ok P C G W) (B:board_ok Q C H V)
 (J:forall x,live C x -> (W x=None <-> V x=None)) (Z:context_agreements P Q C W V) :
 operation (one_name L) (one_name K) C G H W V (fun _=>j).
Proof.
 constructor;auto.
 - split.
   + intros x X. rewrite (proj1 (just_head L x) X). exists j;apply tree_pair.
   + intros x X. rewrite (proj1 (just_head K x) X). exists i;apply tree_pair.
 - intros x X. rewrite (proj1 (just_head L x) X). apply tree_pair.
 - split.
   + intros x y u X Y F T. destruct (Z _ _ _ X Y F T) as [[-> ->]|[a [b [-> [-> R]]]]];auto. exact Logic.I.
   + intros x X. specialize (J x X).
     destruct (W x),(V x) as [y|] eqn:V0;auto;try solve [intuition congruence].
     assert (y=j) by (apply (just_head K);exact (proj2 (proj2 (proj2 (proj2 (proj2 B)))) x y X V0)).
     now subst.
Qed.

Theorem general_forward ar l r X Y s t a b
 (F:Wiring.Good ar X) (T:Wiring.Good ar Y)
 (A:encoded X s a) (B:encoded Y t b) (J:good_rule l r) :
 term_step l r s t -> common_application ar (schema ar l r) X Y.
Proof.
 intro R. destruct (theorem93_direct J R)
   as (d&P&Q&C&G&H&W&V&i&j&u&v&Spec&O&K&N&L&M&Dis&U&Z&Shared&Match&U'&Z').
 pose proof (proj1 (tree_board L G W O) U) as Left.
 pose proof (proj1 (tree_board M H V O) Z) as Right.
 pose proof (same_tree A U') as E. pose proof (same_tree B Z') as E'.
 destruct (pattern_signature K O Left E F) as [p [c g]].
 destruct (pattern_signature N O Right E' T) as [q [_ h]].
 pose proof (operation_tree L M O Left Right Shared Match) as Prod.
 exists (one_name L),(one_name M),C,G,H,W,V,(fun _=>j).
 split.
 - apply Submission.original. exists (fun _=>j). split.
   + exact (root_from _ (op_align Prod) (op_map Prod)).
   + exists d,i,j. split;[exact Spec|]. split;[exact L|]. split;[exact M|].
     split;[exact Dis|]. split;[exact p|]. split;[exact q|auto].
 - split;[exact Prod|]. split;[exact p|]. split;[exact q|]. auto.
Qed.

Theorem general_readback ar l r X Y :
 application ar (schema ar l r) X Y -> TermTransport.independent_step l r X Y.
Proof.
 intros (L&K&C&D&G&H&W&V&eta&k&Rule&N&p&q&c&d&g&h&Ok&U&Z&Y0&A&B).
 apply variants_in_schema in Rule.
 destruct Rule as (mu&_&delta&i&j&Spec&P&Q&Dis&_).
 pose proof (wf_from_signature c) as O. pose proof (wf_from_signature d) as O'.
 exists delta,L,K,C,D,G,H,k,W,V,i,j.
 split;[exact Spec|]. split;[exact O|]. split;[exact O'|].
 split;[exact P|]. split;[exact Q|]. split;[exact Dis|].
 split;[exact (proj2 (tree_board P G W O) U)|].
 split;[exact (proj2 (tree_board Q H V O') Z)|].
 split;[|auto]. destruct Y0 as [I [Y1 [J Y2]]]. split;auto. split;auto. split;auto.
 intros x X0. rewrite (J _ X0). destruct (W x) as [y|] eqn:Y3;[|auto].
 pose proof (proj2 (proj2 (proj2 (proj2 (proj2 U)))) x y X0 Y3) as Root.
 pose proof (proj1 (proj2 (root_at N Root))) as Root'.
 simpl. now rewrite (proj1 (just_head Q _) Root').
Qed.

Theorem fixed_term_correspondence ar l r X Y s t a b :
 good_rule l r -> Wiring.Good ar X -> Wiring.Good ar Y ->
 encoded X s a -> encoded Y t b ->
 (term_step l r s t <-> application ar (schema ar l r) X Y).
Proof.
 intros J F T A B. split.
 - intros R. apply separate. exact (general_forward F T A B J R).
 - intro R. apply (proj2 (Fresh.term_correspondence J A B)).
   exact (general_readback R).
Qed.
Corollary fixed_common_correspondence ar l r X Y s t a b :
 good_rule l r -> Wiring.Good ar X -> Wiring.Good ar Y ->
 encoded X s a -> encoded Y t b ->
 (term_step l r s t <-> common_application ar (schema ar l r) X Y).
Proof.
 intros J F T A B. split.
 - exact (general_forward F T A B J).
 - intro R. exact (proj2 (fixed_term_correspondence J F T A B) (separate R)).
Qed.
Corollary specialized_iff_general ar l r X Y s t a b :
 good_rule l r -> Wiring.Good ar X -> Wiring.Good ar Y ->
 encoded X s a -> encoded Y t b ->
 (TermTransport.independent_step l r X Y <-> application ar (schema ar l r) X Y).
Proof.
 intros J F T A B. rewrite <- (Fresh.term_correspondence J A B).
 exact (fixed_term_correspondence J F T A B).
Qed.

(* Every instance has the underlying properties of a drag rule. *)
Require PatternBalance Reconstruction.
Lemma tree_generated G t i (E:encoded G t i) : PatternBalance.from_roots G.
Proof.
 pose (R:=Reconstruction.reached G (support G)).
 assert (H:(forall t i l,view (shape G) t i l -> R i -> forall x,In x l -> R x) /\
   (forall f h k,views (shape G) f h k ->
       (forall i,In i h -> R i) -> forall x,In x k -> R x)).
 { apply two_ind.
   - intros a j M S J x [<-|[]];auto.
   - intros a j f h l M S V IH J x [<-|T];auto.
     apply IH;auto. intros y Y. eapply Reconstruction.succ_from;[exact J|].
     change (In y (sons (shape G) j)). now rewrite S.
   - intros K x [].
   - intros u j l f h k V IH F KH K x Y. apply in_app_iff in Y as [Y|Y].
     + apply IH;auto. apply K;now left.
     + apply KH;auto. intros y U. apply K;now right. }
 assert (Z:R i) by (apply Reconstruction.seed,support_ok,(just_head E);auto).
 destruct E as (l&V&P&_). intros x X. apply (proj1 H _ _ _ V Z).
 exact (Permutation_in x (Permutation_sym P) X).
Qed.
Lemma left_sprouts G t i (E:encoded G t i) (J:TermDrag.internal t) :
 forall x a,live G x -> label G x=inr a -> Interface.incoming G x.
Proof.
 intros x a X A. pose proof (Permutation_in x (Permutation_sym (proj1 (heads_partition E))) X) as K.
 destruct K as [<-|K];auto. destruct E as [l [V _]]. inversion V;subst;simpl in J;try contradiction.
 unfold label in A. simpl in *. congruence.
Qed.
Theorem instance_patterns ar l r L K (J:good_rule l r)
 (U:instances (schema ar l r) L K) :
 PatternBalance.from_roots L /\ PatternBalance.from_roots K /\
 (forall x a,live L x -> label L x=inr a -> Interface.incoming L x) /\
 SumFamily.compatible [(L:Sharing.graph);(K:Sharing.graph)].
Proof.
 apply variants_in_schema in U. destruct U as (mu&_&d&i&j&Spec&P&Q&Dis&_).
 split;[exact (tree_generated P)|]. split;[exact (tree_generated Q)|].
 split;[exact (left_sprouts P (proj1 (preserves_rule d J)))|].
 split;intros D E x [<-|[<-|[]]] [<-|[<-|[]]];intros;auto;exfalso;eauto.
 all:apply (Dis x);assumption.
Qed.

