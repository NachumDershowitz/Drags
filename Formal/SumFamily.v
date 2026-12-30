(* Joint compatibility and all parenthesizations of a finite sum, Lemma 62.
   The carrier is deduplicated before concatenating the rows. Each
   source therefore contributes exactly once and every indexed slot
   of its row counts, even if several slots have the same target. *)
From Coq Require Import List Arith Lia Bool Permutation.
Require Import Wiring Sharing Sums Product.
Import ListNotations.
Set Implicit Arguments.

Fixpoint owner (L:list graph) x :=
 match L with
 | [] => empty
 | D::M => if has D x then D else owner M x
 end.
Definition carrier L := nodup Nat.eq_dec (flat_map verts L).
Definition row L y := args (owner L y) y.
Definition incoming L x :=
 count_occ Nat.eq_dec (flat_map (row L) (carrier L)) x.
Definition assembled L := Graph (carrier L) (fun x=>label (owner L x) x)
 (row L) (fun x=>deg (owner L x) x - incoming L x).

Definition family_ok ar L := forall D, In D L -> Good ar D.
Definition compatible L :=
 (forall D E x, In D L -> In E L -> live D x -> live E x ->
   label D x=label E x /\ args D x=args E x /\ deg D x=deg E x) /\
 (forall D E x, In D L -> In E L -> D<>E -> live D x -> live E x ->
   incoming L x<=deg D x).
Definition components L G := forall D,In D L -> part D G.
Definition sum_spec L G := components L G /\
 (forall x,live G x <-> exists D,In D L /\ live D x).

Lemma assembled_live L x : live (assembled L) x <-> exists D,In D L /\ live D x.
Proof.
 change (In x (nodup Nat.eq_dec (flat_map verts L)) <-> exists D,In D L /\ live D x).
 rewrite nodup_In, in_flat_map. reflexivity.
Qed.
Lemma owner_spec L x : live (assembled L) x -> In (owner L x) L /\ live (owner L x) x.
Proof.
 rewrite assembled_live. induction L as [|D L IH]; intros [E [P X]];[contradiction|].
 simpl. destruct (has D x) eqn:H.
 - apply has_iff in H. auto.
 - destruct P as [<-|P];[apply has_iff in X;congruence|].
   destruct (IH (ex_intro _ E (conj P X)));auto.
Qed.
Lemma family_match L (A:compatible L) D x (P:In D L) (X:live D x) :
 label D x=label (assembled L) x /\ args D x=args (assembled L) x /\
 deg D x=deg (owner L x) x.
Proof.
 destruct (owner_spec L x ltac:(apply assembled_live;eauto)) as [Q Y].
 exact (proj1 A D _ x P Q X Y).
Qed.
Lemma assembled_good ar L (F:family_ok ar L) : Good ar (assembled L).
Proof.
 constructor.
 - apply NoDup_nodup.
 - intros x X. destruct (owner_spec L x X) as [P Y]. exact (shape (F _ P) x Y).
 - intros x y X Y. destruct (owner_spec L x X) as [P Z]. apply assembled_live.
   exists (owner L x). split;[exact P|exact (closed (F _ P) x y Z Y)].
Qed.

(* At an unshared target every incoming slot is already in its sole
   operand. A violation would therefore require another operand. *)
Lemma every_budget ar L (F:family_ok ar L) (A:compatible L) D x
 (P:In D L) (X:live D x) : incoming L x<=deg D x.
Proof.
 destruct (le_dec (incoming L x) (deg D x)) as [H|H];[auto|].
 assert (K:Wiring.pred (assembled L) x <= Wiring.pred D x).
 { rewrite !pred_sum. apply supported_le.
   - exact (unique (assembled_good F)).
   - intros y _ Y. now rewrite (proj1 (proj2 (family_match A D y P Y))).
   - intros y Y N. apply count_occ_not_In. intro I.
     destruct (owner_spec L y Y) as [Q Z].
     assert (M:D<>owner L y) by (intro R;apply N;rewrite R;exact Z).
     exact (H (proj2 A D _ x P Q M X (closed (F _ Q) y x Z I))). }
 change (incoming L x<=Wiring.pred D x) in K. unfold deg. lia.
Qed.
Theorem assemble ar L (F:family_ok ar L) (A:compatible L) :
 Good ar (assembled L) /\ sum_spec L (assembled L).
Proof.
 split;[exact (assembled_good F)|]. split;[|apply assembled_live].
 intros D P x X. destruct (family_match A D x P X) as [J [K H]].
 split; [apply assembled_live;eauto|]. split;auto. split;auto.
 change (deg D x=deg (owner L x) x-incoming L x+incoming L x).
 pose proof (every_budget F A D x P X). lia.
Qed.

Lemma ambient_compatible ar L G (F:family_ok ar L) (P:components L G) :
 compatible L.
Proof.
 split.
 - intros D E x U V X Y.
   destruct (P D U x X) as [_ [H [K W]]],(P E V x Y) as [_ [I [M N]]].
   repeat split;congruence.
 - intros D E x U V _ X Y.
   change (Wiring.pred (assembled L) x <= deg D x).
   rewrite (part_degree x (P D U) X). unfold deg.
   assert (K:Wiring.pred (assembled L) x <= Wiring.pred G x).
   { apply pred_mono;[exact (wf_from_signature (assembled_good F))|].
     intros y Z. destruct (owner_spec L y Z) as [T A].
     destruct (P _ T y A) as [B [_ [C _]]]. split;assumption. }
   lia.
Qed.
Theorem family_ambient ar L (F:family_ok ar L) :
 compatible L <-> exists G, Good ar G /\ components L G.
Proof.
 split.
 - intro A. destruct (assemble F A) as [g [P _]]. eauto.
 - intros [G [_ P]]. exact (ambient_compatible F P).
Qed.
Theorem joint_triple ar C D E (F:family_ok ar [C;D;E]) :
 compatible [C;D;E] <-> joint ar C D E.
Proof.
 rewrite (family_ambient F). unfold joint,components. split.
 - intros [G [g P]]. exists G. split;auto. split;[apply P;simpl;auto|split;apply P;simpl;auto].
 - intros [G [g [U [V W]]]]. exists G. split;auto.
   intros A [<-|[<-|[<-|[]]]];auto.
Qed.
Lemma sum_part L G H (U:sum_spec L G) (P:components L H) : part G H.
Proof.
 intros x X. destruct (proj1 (proj2 U x) X) as [D [I Y]].
 destruct (proj1 U D I x Y) as [_ [A [B C]]].
 destruct (P D I x Y) as [Z [E [M N]]]. repeat split;auto;congruence.
Qed.
Theorem family_unique L G H (g:graph_ok G) (h:graph_ok H)
 (U:sum_spec L G) (V:sum_spec L H) : same_data G H.
Proof.
 apply (on_common g h (sum_part U (proj1 V)) (self_part H)).
 intro x. rewrite (proj2 U),(proj2 V). reflexivity.
Qed.
Lemma empty_spec : sum_spec [] empty.
Proof.
 split;[intros D I;contradiction|]. intro x.
 split;[contradiction|intros [D [I _]];contradiction].
Qed.
Lemma union_spec L M D E S (A:sum_spec L D) (B:sum_spec M E) (U:union D E S) :
 sum_spec (L++M) S.
Proof.
 destruct A as [P X], B as [Q Y], U as [R [T Z]]. split.
 - intros G I. apply in_app_iff in I.
   destruct I as [I|I]; [exact (part_chain (P G I) R)|exact (part_chain (Q G I) T)].
 - intro x. rewrite Z,X,Y. split.
   + intros [[G [I K]]|[G [I K]]]; exists G; rewrite in_app_iff;auto.
   + intros [G [I K]]. apply in_app_iff in I. destruct I; eauto.
Qed.
Inductive parentheses :=
 | unit_expr
 | one (D:graph)
 | join (a b:parentheses).
Fixpoint operands p :=
 match p with
 | unit_expr=>[]
 | one D=>[D]
 | join a b=>operands a++operands b
 end.
Inductive value : parentheses -> graph -> Prop :=
 | zero_val : value unit_expr empty
 | leaf_val D : value (one D) D
 | join_val a b D E S : value a D -> value b E -> union D E S -> value (join a b) S.
Lemma value_spec p S (H:value p S) : sum_spec (operands p) S.
Proof.
 induction H.
 - exact empty_spec.
 - exact (leaf_spec (atom D)).
 - exact (union_spec IHvalue1 IHvalue2 H1).
Qed.
Lemma eval_exists ar G p (g:Good ar G)
 (F:family_ok ar (operands p)) (P:components (operands p) G) :
 exists S,Good ar S /\ part S G /\ value p S.
Proof.
 induction p as [|D|a A b B].
 - exists empty. split;[constructor;[constructor|intros x X;contradiction|intros x y X;contradiction]|].
   split;[apply empty_part|constructor].
 - exists D. split;[apply F;simpl;auto|]. split;[apply P;simpl;auto|constructor].
 - simpl in F,P. destruct A as [D [d [R V]]].
   + intros D I. apply F,in_app_iff. auto.
   + intros D I. apply P,in_app_iff. auto.
   + destruct B as [E [e [T W]]].
     * intros E I. apply F,in_app_iff. auto.
     * intros E I. apply P,in_app_iff. auto.
     * destruct (sums_exist g (wf_from_signature d) (wf_from_signature e) R T)
         as [S [s [U J]]].
       exists S. split;auto. split;auto. exact (join_val V W J).
Qed.

Theorem subfamily_compatible ar L M (F:family_ok ar L) (A:compatible L)
 (I:incl M L) : family_ok ar M /\ compatible M.
Proof.
 assert (H:family_ok ar M) by (intros D U;apply F,I;auto).
 destruct (assemble F A) as [g [P _]]. split;auto.
 apply (family_ambient H). exists (assembled L). split;auto.
 intros D U. apply P,I;auto.
Qed.
Lemma reindex L M S (I:incl M L) (J:incl L M) (U:sum_spec L S) :
 sum_spec M S.
Proof.
 destruct U as [P X]. split.
 - intros D U. apply P,I;auto.
 - intro x. rewrite X. split;intros [D [V Y]];exists D;split;auto.
Qed.
(* The expression may have any bracketing and order. Repetition and
   insertion of units are harmless. All values agree on the carrier,
   labels, ordered successors and root multiplicities. *)
Theorem lemma62_family ar L (F:family_ok ar L) (A:compatible L) :
 exists G,Good ar G /\ sum_spec L G /\
  (forall S,graph_ok S -> sum_spec L S -> same_data S G) /\
  (forall p, incl (operands p) L -> incl L (operands p) ->
   (exists S,Good ar S /\ value p S) /\
   (forall S,graph_ok S -> value p S -> same_data S G)).
Proof.
 destruct (assemble F A) as [g U]. exists (assembled L).
 split;[exact g|]. split;[exact U|]. split.
 - intros S s V. exact (family_unique s (wf_from_signature g) V U).
 - intros p I J. pose proof (reindex I J U) as P. split.
   + destruct (eval_exists p g (proj1 (subfamily_compatible F A I)) (proj1 P))
        as [S [s [_ V]]]. eauto.
   + intros S s V. exact (family_unique s (wf_from_signature g) (value_spec V) P).
Qed.
Corollary lemma62_all ar L p q S T (F:family_ok ar L) (A:compatible L)
 (I:Permutation L (operands p)) (J:Permutation L (operands q))
 (s:graph_ok S) (t:graph_ok T) (V:value p S) (W:value q T) :
 same_data S T.
Proof.
 destruct (lemma62_family F A) as [G [_ [_ [_ K]]]].
 assert (H:forall x, Permutation L (operands x) ->
             forall B, graph_ok B -> value x B -> same_data B G).
 { intros x X. assert (U:incl (operands x) L) by (intros y Y;exact (Permutation_in y (Permutation_sym X) Y)).
   assert (R:incl L (operands x)) by (intros y Y;exact (Permutation_in y X Y)).
   exact (proj2 (K x U R)). }
 exact (data_trans (H p I S s V) (data_sym (H q J T t W))).
Qed.

(* Binary specialization. Agreement on successor rows already implies
   closure of the intersection for both operands. *)
Theorem compatible_pair ar D E (d:Good ar D) (e:Good ar E) :
 compatible [D;E] <-> exists S, Good ar S /\ union D E S.
Proof.
 assert (F:family_ok ar [D;E]) by (intros A [<-|[<-|[]]];auto).
 rewrite (family_ambient F). split.
 - intros [G [g P]].
   destruct (sums_exist g (wf_from_signature d) (wf_from_signature e)
     (P D ltac:(simpl;auto)) (P E ltac:(simpl;auto))) as [S [s [_ U]]].
   eauto.
 - intros [S [s [U [V _]]]]. exists S. split;auto.
   intros A [<-|[<-|[]]];auto.
Qed.
Lemma overlap_closed D E (d:graph_ok D) (e:graph_ok E) (C:compatible [D;E])
 x y (X:live D x) (Y:live E x) (K:In y (args D x) \/ In y (args E x)) :
 live D y /\ live E y.
Proof.
 destruct (proj1 C D E x ltac:(simpl;auto) ltac:(simpl;auto) X Y) as [_ [A _]].
 rewrite A in K. split; [apply (closed_args d x y X);rewrite A|apply (closed_args e x y Y)];tauto.
Qed.

Definition outside D E := filter (fun x=>negb (has D x)) (verts E).
Definition new_edges D E x :=
 vsum (outside D E) (fun y=>count_occ Nat.eq_dec (args E y) x).
Lemma fresh_sources D E y : In y (outside D E) <-> live E y /\ ~live D y.
Proof.
 unfold outside. rewrite filter_In,<- (has_iff D y).
 unfold live.
 destruct (has D y);simpl;intuition discriminate.
Qed.
Lemma added_edges D E S (d:graph_ok D) (e:graph_ok E) (s:graph_ok S)
 (U:union D E S) x : Wiring.pred S x=Wiring.pred D x+new_edges D E x.
Proof.
 destruct U as [P [Q K]].
 assert (H:Permutation (verts S) (verts D ++ outside D E)).
 { apply NoDup_Permutation; [exact (once s)| |].
   - apply NoDup_app; [exact (once d)|apply NoDup_filter;exact (once e)|].
     intros y Y Z. apply fresh_sources in Z. tauto.
   - intro y. rewrite in_app_iff,fresh_sources.
     change (live S y <-> live D y \/ live E y /\ ~live D y).
     rewrite K,<- (has_iff D y). destruct (has D y);intuition discriminate. }
 rewrite !pred_sum,(vsum_perm _ H),vsum_plus. unfold new_edges. f_equal.
 - apply vsum_ext. intros y Y. now rewrite (proj1 (proj2 (proj2 (P y Y)))).
 - apply vsum_ext. intros y Y. apply fresh_sources in Y.
   now rewrite (proj1 (proj2 (proj2 (Q y (proj1 Y))))).
Qed.
Theorem sum_roots D E S (d:graph_ok D) (e:graph_ok E) (s:graph_ok S)
 (U:union D E S) x (X:live D x) :
 roots S x=roots D x-new_edges D E x /\ (~live E x -> roots S x=roots D x).
Proof.
 pose proof (part_degree x (proj1 U) X) as H. unfold deg in H.
 pose proof (added_edges d e s U x). split;[lia|].
 intro N. pose proof (outside_pred x s e U N). lia.
Qed.
