(* Stacking descriptions of two products, including split inputs.
   Each row of the inner family is paired with each outer row, not
   just with the first outer choice. *)
From Coq Require Import List Arith Lia Bool.
Require Import Sharing ChurchRosser Indexed Interface Frames Draw Single
 Stack StackSound StackProject BoundNames Protocol Reattach Lift Hygiene
 Monotonicity NamedSum NamedWeakening Inner RenamingIso Occurrence89.
Set Implicit Arguments.

Lemma row_drawing f g L k D Y :
 drawn (stack (single f (row f k)) (single g (col f k)) L) D Y ->
 drawn (single (stack f g L) k) D Y.
Proof. intros [c [R [I J]]]. exists c. split;[destruct R;constructor;assumption|split;assumption]. Qed.

Lemma stack_family f g L D P X :
 labels D L -> family_draw f D P -> family_draw g P X ->
 family_draw (stack f g L) D X.
Proof.
 intros A B C k K. destruct (indices f g K) as [I J].
 destruct (C _ J) as [V [H W]].
 assert (F:family_draw (single f (row f k)) D P).
 { intros i _. exact (B _ I). }
 pose proof (stack_sound A F (plan_sound H)) as S.
 destruct (plan_drawn S) as [Y R]. exists Y;split.
 - eapply row_drawing. exact R.
 - exact (named_trans W (stack_indexed A F H R)).
Qed.

Lemma combine L R D E P Q :
 face L R -> inner_plan L R D E -> inner_plan D E P Q ->
 inner_plan L R P Q.
Proof.
 intros A [f [S [J K]]] [g [T [U V]]].
 destruct (tags A) as [B [X Y]].
 exists (stack f g B). split;[exact (stack_supported X J S T)|].
 split;[exact (stack_family X J U)|exact (stack_family Y K V)].
Qed.
Lemma shift_outputs L R P Q X Y :
 inner_plan L R P Q -> indexed X P -> indexed Y Q ->
 inner_plan L R X Y.
Proof.
 intros [f [S [J K]]] I T. exists f. split;auto.
 split;intros i H;[destruct (J _ H) as [U [A B]]|destruct (K _ H) as [U [A B]]];
   exists U;split;auto;eapply named_trans;eauto.
Qed.
Lemma old_plan D E X Y :
 face D E -> Indexed.plug D E X Y -> inner_plan D E X Y.
Proof.
 intros A B. destruct (inner A B) as [f [_ [S G]]]. exists f. split;auto.
 split;intros i I;destruct (G i I) as [U [V [J [K [P Q]]]]];eauto.
Qed.
Lemma sum_witness D E K P Q :
 aligned D E -> distinct_roots D K ->
 together D K P -> together E K Q ->
 exists X Y, Indexed.plug D E X Y /\ indexed P X /\ indexed Q Y.
Proof.
 intros A B C H. destruct (choose_context K (verts D++verts E)) as [T [I J]].
 pose proof (distinct_replace I B) as B'.
 destruct (build_literal B' ltac:(intros;apply J,in_or_app;auto)) as [X U].
 destruct (build_literal (distinct_keep A B') ltac:(intros;apply J,in_or_app;auto)) as [Y V].
 exists (lift_empty X),(lift_empty Y). split.
 - do 6 eexists. exact (empty_ext U V A).
 - split.
   + eapply named_trans;[exact (same_together C (keep_together (named_refl D) I (literal_sum U)))|].
     exact (rename_index (reindex_rename (exact_nil X))).
   + eapply named_trans;[exact (same_together H (keep_together (named_refl E) I (literal_sum V)))|].
     exact (rename_index (reindex_rename (exact_nil Y))).
Qed.

Lemma align_trans X Y Z : aligned X Y -> aligned Y Z -> aligned X Z.
Proof.
 intros [A B] [C D]. split;intros u U.
 - destruct (A u U) as [v V]. destruct (C v (proj1 (proj2 V))) as [w W].
   exists w;exact (mate_cat V W).
 - destruct (D u U) as [v V]. destruct (B v (proj1 V)) as [w W].
   exists w;exact (mate_cat W V).
Qed.

Lemma budget_support f D zs :
 enumerates f zs -> budget f D zs -> supported f D.
Proof.
 intros [_ Z] B x X K. destruct (B _ X) as [k [R C]].
 destruct (Nat.eq_dec (debit f zs (name D x)) 0) as [E|E].
 - left. rewrite E,Nat.add_0_l in C. destruct R as [[U _]|[n N]].
   + destruct X;lia.
   + exists n;now rewrite C.
 - right. exists 0. split;[apply nonempty|]. left.
   assert (I:In (inl (name D x)) (slots f zs)).
   { apply (proj2 (count_occ_In adec _ _)). unfold debit in E;lia. }
   apply in_flat_map in I. destruct I as [z [J H]]. exists z;split;[apply Z|];auto.
Qed.
Lemma unit_family f D X : count f=1 -> drawn f D X -> family_draw f D X.
Proof.
 intros C [c [A [B F]]] i I. assert (i=0) by lia. subst i.
 exists X. split;[|apply named_refl]. exists c. split;[constructor|split].
 - exact (owner_ok A).
 - intros j a J. simpl in J. exact (@used _ _ _ _ A 0 a (nonempty f)).
 - intros j x J. simpl in J. assert (j=0) by lia. subst j. exact (inside_data A x (nonempty f)).
 - intros j z J. simpl in J. assert (j=0) by lia. subst j. exact (outside_data A z (nonempty f)).
 - intros u U. destruct (exhaustive A _ U) as [j [J H]]. assert (j=0) by lia. subst j.
   exists 0;split;auto.
 - exact (root_out A).
 - exact (root_in A).
 - intros j k a b [J H] [K M]. simpl in J,K. assert (j=0) by lia. assert (k=0) by lia.
   subst j k. exact (B 0 0 a b (conj (nonempty f) H) (conj (nonempty f) M)).
 - exact F.
Qed.
Lemma port_plan f zs D E P Q :
 cuttable f zs -> budget f D zs -> drawn f D P -> drawn f E Q ->
 inner_plan D E P Q.
Proof.
 intros [C [Z _]] B A H. exists f. split;[exact (budget_support Z B)|].
 split;apply unit_family;auto.
Qed.
