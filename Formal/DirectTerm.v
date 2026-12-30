(* The paragraph following Lemma 94.  Instantiate just the variables with
   unequal multiplicities, then use the resulting pair as a literal rule.
   Variables in the inserted terms remain free.  The other occurrences take
   their separate copies from one common context, with no spare component. *)
From Coq Require Import List Arith Lia Sorting.Permutation.
Require Import Terms TermsForward TermBridge TreeIso LiteralRule
               StockWiring StockSide StockData StockBuild ForestResult MaxCopies.
Require Pair87 ExplicitMaps Submission Indexed.
Import TermDrag NamedTrees ListNotations.
Set Implicit Arguments.

Lemma only_tree G t i : forest_encoded G (join t empty) [i] -> encoded G t i.
Proof.
 intros (l&V&P&D&R). inversion V;subst.
 match goal with H : views _ empty _ _ |- _ => inversion H;subst end.
 rewrite app_nil_r in P. eexists. split;[eassumption|auto].
Qed.

(* Generalization of the construction to patterns that also have free
   leaves. An inactive label is left alone throughout the entire product. *)
Definition direct_targets A u (b:table) (w:W.Board) C :=
 forall x a, In x u -> mark A x=inr a ->
  match b a with
  | None => w x=None
  | Some q => exists y, w x=Some y /\ read_graph C y q
  end.

Lemma attach_direct A K z o k p i u b stock c m
 (O:view A (fill K (spr z)) o k) (P:view A p i u)
 (S:views A (kids stock) c m) (D:NoDup (k++u++m))
 (F0:clean_supply b K p z) (M:Permutation stock (inventory b p)) :
 let C:=ambient A K o k c m in
 exists G w,
   product_data G C (graph A [i] u) w i /\ injective w /\
   direct_targets A u b w C /\ frame_domain A K k z w /\
   (forall x, In x m -> w x=None) /\
   (forall y, In y c -> exists x, w x=Some y) /\
   encoded (W.wired G w) (fill K (inst (read b) p)) (W.rho G w (entry K o i)).
Proof.
 intro C. destruct F0 as [Clean [Z [Zp Zs]]].
 destruct (reorder M S) as (h&v&F&Ph&Pm).
 assert (All:views A (kids (inventory b p ++ [])) (h++[]) (v++[]))
   by (now rewrite !app_nil_r).
 assert (D':NoDup (partK K k++u++v++[])).
 { rewrite app_nil_r. eapply Permutation_NoDup;
   [apply Permutation_app_head,Permutation_app_head; exact Pm|now apply cutD]. }
 destruct (@compile_board A K z o k p i u b h v [] [] [] O P All F D' Z) as (w&R).
 set (G:=combined A K o k i u (h++[]) (v++[])) in *.
 pose proof R as R0. destruct R0 as [Valid [Inj [Pat [Outer [Free Hole]]]]].
 assert (Inactive:forall x a, In x u -> mark A x=inr a -> b a=None -> w x=None).
 { intros x a X L N. pose proof (proj1 Pat x X) as Keep.
   unfold active in Keep. rewrite L,N in Keep. now apply W.kept. }
 assert (Coh:Sg.coherent G w).
 { apply (@coherent G w b z i);auto.
   - exact (forest_ok (above_views K O (more P All)) D').
   - intros x a X L. change (mark A x=inr a) in L.
     change (In x (partK K k++u++v++[])) in X.
     apply in_app_iff in X as [J|J].
     + specialize (Hole _ J). unfold active,hole in Hole. rewrite L in Hole.
       destruct (Nat.eq_dec a z);auto. rewrite Clean;[auto|left].
       pose proof (proj2 (proj1 (leaves A) _ _ _ O x a (part_sub K k x J) L)) as H.
       apply fill_names in H;simpl in H. intuition congruence.
     + apply in_app_iff in J as [J|J].
       * pose proof (proj2 (proj1 (leaves A) _ _ _ P x a J L)) as H.
         destruct (Nat.eq_dec a z);[congruence|].
         destruct (b a) as [q|] eqn:B; [|eauto].
         destruct (@payload_actual A K z o k p i u b h v [] [] w P F R x a J L q B)
           as (y&l&_&E&_&_&A1&A2). eauto.
       * pose proof (Free _ J) as H. rewrite app_nil_r in J.
         destruct (@passive _ _ _ _ F x a J L) as (q&I&T).
         destruct (Nat.eq_dec a z);[subst;exfalso;exact (Zs _ I T)|].
         rewrite Clean;[auto|right;eauto]. }
 assert (Hc:Permutation (h++[]) c) by (rewrite app_nil_r;auto using Permutation_sym).
 assert (Vm:Permutation (v++[]) m) by (rewrite app_nil_r;auto using Permutation_sym).
 destruct (@stock_data A K z o k p i u b h v [] [] [] c m w O P All F D'
    Hc Vm R Coh) as [Data Targets].
 exists G,w. split;[exact Data|]. split;[exact Inj|]. split.
 - intros x a X L. destruct (b a) as [q|] eqn:B;[|eauto].
   destruct (@payload_actual A K z o k p i u b h v [] [] w P F R x a X L q B)
     as (y&l&Y&T&Tl&Sub&_).
   exists y. split;auto. exists l. split;[unfold C,ambient;now rewrite shapeg|].
   apply incl_appr. intros j J. apply (Permutation_in j (Permutation_sym Pm));auto.
 - split.
   + intros x X. specialize (Hole x X). unfold active,hole in *.
     destruct (mark A x);[intuition|]. destruct (Nat.eq_dec n z);intuition congruence.
   + split.
     * intros x X. apply Free. rewrite app_nil_r. exact (Permutation_in x Pm X).
     * split.
       -- intros y Y. apply Targets;auto. exact (Permutation_in y Ph Y).
       -- apply only_tree. exact (@exact_output A K z o k p i u b h v [] [] [] w
            O P All F (no_trees A) D' Z R).
Qed.

(* Both products account for every vertex of the unaugmented trees. *)
Lemma no_surplus ar p q K b X Y s t a d
 (F:W.Good ar X) (T:W.Good ar Y) (A1:encoded X s a) (B1:encoded Y t d)
 (L:product b K p s (inventory b p)) (R:product b K q t (inventory b q))
 (Pair:Permutation (inventory b p) (inventory b q)) :
 common_application ar (literal_rule ar p q) X Y.
Proof.
 apply product_spec in L as [Cl [Es _]]. apply product_spec in R as [Cr [Et _]].
 destruct (finite_names (outside K++vars p++vars q++
        flat_map vars (inventory b p)++flat_map vars (inventory b q))) as [z Z].
 assert (Fresh: ~In z (outside K++vars p++vars q++
        flat_map vars (inventory b p)++flat_map vars (inventory b q))).
 { intro I. specialize (Z z I). lia. }
 rewrite !in_app_iff, !in_flat_map in Fresh.
 assert (Fp:clean_supply b K p z) by (unfold clean_supply;firstorder).
 assert (Fq:clean_supply b K q z) by (unfold clean_supply;firstorder).
 destruct (allocate_parts (fill K (spr z)) p q (inventory b p))
    as (A&o&i&j&k&u&v&h&m&N&O&U&V&M).
 assert (Nl:NoDup (k++u++m)).
 { rewrite app_assoc. apply (omit (k++u) v m). now rewrite <-app_assoc. }
 assert (Nr:NoDup (k++v++m)) by (exact (omit k u (v++m) N)).
 destruct (attach_direct O U M Nl Fp (Permutation_refl _)) as
    (G&w&Pl&_&Targets&Hole&Off&_&Out).
 destruct (attach_direct O V M Nr Fq Pair) as
    (H&w'&Pr&_&Targets'&Hole'&Off'&_&Out').
 set (C:=ambient A K o k h m) in *.
 set (P:=graph A [i] u) in *. set (Q:=graph A [j] v) in *.
 destruct (proj1 (nd_parts _ _) N) as [_ [Nuv _]].
 destruct (proj1 (nd_parts _ _) Nuv) as [Nu [Nv J]].
 pose proof (unit_tree U Nu) as E1. pose proof (unit_tree V (proj1 (proj1 (nd_parts _ _) Nv))) as E2.
 assert (O1:Sg.graph_ok C).
 { apply (forest_ok (above_views K O M)). now apply cutD, (omit k u m). }
 assert (Dis:forall x,Sg.live P x -> ~Sg.live Q x).
 { intros x I J1. apply (J _ I),in_app_iff;auto. }
 assert (Domains:forall x,Sg.live C x -> (w x=None <-> w' x=None)).
 { intros x I. change (In x (partK K k++m)) in I.
   apply in_app_iff in I as [I|I].
   - rewrite (Hole x I),(Hole' x I);tauto.
   - rewrite (Off x I),(Off' x I);tauto. }
 assert (Matches:context_agreements P Q C w w').
 { intros x y a0 X0 Y0 L0 R0. specialize (Targets x a0 X0 L0).
   specialize (Targets' y a0 Y0 R0). destruct (b a0);[|auto].
   destruct Targets as [v1 [W1 J1]], Targets' as [v2 [W2 J2]].
   right. exists v1,v2. split;auto. split;auto. exact (view_bisim J1 J2). }
 pose proof (proj1 (tree_board E1 G w O1) Pl) as Left.
 pose proof (proj1 (tree_board E2 H w' O1) Pr) as Right.
 rewrite <- Es in Out. rewrite <- Et in Out'.
 pose proof (same_tree A1 Out) as Final1. pose proof (same_tree B1 Out') as Final2.
 destruct (pattern_signature (tree_ok E1) O1 Left Final1 F) as [p0 [c0 g0]].
 destruct (pattern_signature (tree_ok E2) O1 Right Final2 T) as [q0 [_ h0]].
 pose proof (operation_tree E1 E2 O1 Left Right Domains Matches) as Prod.
 exists (one_name E1),(one_name E2),C,G,H,w,w',(fun _=>j).
 split.
 - apply Submission.original. exists (fun _=>j). split.
   + exact (ExplicitMaps.root_from _ (Pair87.op_align Prod) (Pair87.op_map Prod)).
   + exists i,j. split;[exact E1|]. split;[exact E2|]. split;[exact Dis|].
     split;[exact p0|]. split;[exact q0|reflexivity].
 - split;[exact Prod|]. split;[exact p0|]. split;[exact q0|].
   split;[exact c0|]. split;[exact g0|]. split;[exact h0|]. auto.
Qed.

(* delta is theta restricted to the variables with different counts.
   The table binds only variables of the rule with equal positive counts. *)
Definition delta l r (theta:subst) : subst :=
 fun x => if paired l r x then spr x else theta x.
Definition paired_table l r (theta:subst) : table :=
 fun x => if in_dec Nat.eq_dec x (vars l)
          then if paired l r x then Some (theta x) else None
          else None.

Lemma partial_instance l r K theta
 (Fr:fresh l (fill K (inst theta l))) p (Sub:incl (vars p) (vars l)) :
 let b:=paired_table l r theta in let d:=delta l r theta in
 product b K (inst d p) (fill K (inst theta p)) (inventory b (inst d p)) /\
 inventory b (inst d p) = map theta (filter (paired l r) (vars p)).
Proof.
 intros b d.
 assert (Off:forall y, In y (vars (fill K (inst theta l))) -> b y=None).
 { intros y H. unfold b,paired_table. destruct (in_dec Nat.eq_dec y (vars l));auto.
   exfalso. exact (Fr y i H). }
 assert (Free:forall x,In x (vars p) -> forall y, In y (vars (theta x)) -> b y=None).
 { intros x X y Y. apply Off,fill_names. right. apply var_image. exists x;auto. }
 assert (On:forall x,In x (vars p) -> paired l r x=true -> b x=Some (theta x)).
 { intros x X H. unfold b,paired_table. rewrite H.
   destruct (in_dec Nat.eq_dec x (vars l));auto. contradiction (n (Sub x X)). }
 assert (Output:inst (read b) (inst d p)=inst theta p).
 { rewrite (proj1 (TermDrag.comp _ _)). apply (proj1 (agree _ _)).
   intros x X. unfold d,delta. destruct (paired l r x) eqn:Eq.
   - simpl. unfold read. now rewrite On.
   - apply (proj1 (no_change _)). intros y Y. unfold read. now rewrite (Free x X y Y). }
 split.
 - apply product_spec. split;[|now rewrite Output].
   eapply recover_clean;[now rewrite Output|].
   intros y Y. apply fill_names in Y as [Y|Y].
   + apply Off,fill_names;auto.
   + apply var_image in Y as [x [X Z]]. exact (Free x X y Z).
 - unfold inventory. rewrite (proj1 (variables _)),flat_assoc. apply flat_filter.
   intros x X. unfold d,delta. destruct (paired l r x) eqn:Eq.
   + simpl. unfold take. now rewrite On.
   + apply inactive. exact (Free x X).
Qed.

Theorem direct_after_94 ar l r K theta X Y a d
 (Rule:good_rule l r) (Fr:fresh l (fill K (inst theta l)))
 (F:W.Good ar X) (T:W.Good ar Y)
 (Left:encoded X (fill K (inst theta l)) a)
 (Right:encoded Y (fill K (inst theta r)) d) :
 let u:=delta l r theta in
 let B:=literal_rule ar (inst u l) (inst u r) in
 common_application ar B X Y /\ application ar B X Y.
Proof.
 intros u B.
 destruct (@partial_instance l r K theta Fr l (incl_refl _)) as [P M].
 destruct (@partial_instance l r K theta Fr r (proj2 Rule)) as [Q N].
 assert (Step:common_application ar B X Y).
 { refine (no_surplus F T Left Right P Q _).
   rewrite M,N. apply Permutation_map,pairing. }
 exact (conj Step (TermBridge.separate Step)).
Qed.

(* The freshness convention in Theorem 93 is always available. The
   simultaneous shift preserves the occurrence counts used to choose B. *)
Lemma shift_count n t x :
 occ (inst (renameN n) t) (n+x) = occ t x.
Proof.
 unfold occ. rewrite renameN_vars. generalize (vars t).
 induction l as [|y ys IH]; simpl;auto.
 rewrite IH. destruct (Nat.eq_dec (n+y) (n+x)),(Nat.eq_dec y x); lia.
Qed.

Theorem direct_fresh_variant ar l r K theta X Y a d
 (Rule:good_rule l r) (F:W.Good ar X) (T:W.Good ar Y)
 (Left:encoded X (fill K (inst theta l)) a)
 (Right:encoded Y (fill K (inst theta r)) d) :
 exists n,
 let l':=inst (renameN n) l in let r':=inst (renameN n) r in
 let theta':=read (connect theta n) in
 let u:=delta l' r' theta' in
 let B:=literal_rule ar (inst u l') (inst u r') in
 fresh l' (fill K (inst theta l)) /\
 inst theta' l'=inst theta l /\ inst theta' r'=inst theta r /\
 (forall x, u (n+x) = if paired l r x then spr (n+x) else theta x) /\
 common_application ar B X Y /\ application ar B X Y.
Proof.
 destruct (finite_names (vars (fill K (inst theta l)))) as [n High].
 assert (Fr:fresh (inst (renameN n) l) (fill K (inst theta l))).
 { intros y Y0 Y1. apply High in Y1. rewrite renameN_vars, in_map_iff in Y0.
   destruct Y0 as [x [E _]]. lia. }
 exists n. cbv zeta. split;[exact Fr|].
 split;[apply renameN_inst|]. split;[apply renameN_inst|]. split.
 - intro x. unfold delta,paired. rewrite !shift_count. unfold read. now rewrite connect_at.
 - refine (@direct_after_94 ar _ _ K _ X Y a d
          (preserves_rule (renameN n) Rule) _ F T _ _);now rewrite renameN_inst.
Qed.
