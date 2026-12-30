(* Section 8, Lemma 94. Extract the substitution from the given switchboards.
   This argument uses no information about how the rule was applied, the
   number of spare copies, or any left-to-right ordering of the targets. *)
From Coq Require Import Arith List Sorting.Permutation.
Require Import Terms TermsForward StockModel StockTargets ValueRead.
Import TermDrag NamedTrees ListNotations.
Set Implicit Arguments.

(* A target is read in its own context before wiring and at the resolved
   pattern leaf afterwards. The cells of that entire component survive. *)
Definition chosen_value (P C G:W.Drag) (w:W.Board) a t :=
 exists x y, In x (W.names P) /\ W.lbl P x=inr a /\ w x=Some y /\
             read_graph C y t /\ read_graph (W.wired G w) (W.rho G w x) t.

Lemma target_read K z p P C G w i o (L:inequality_side K z p P C G w i o)
 x a (X:In x (W.names P)) (A:W.lbl P x=inr a) :
 exists y t, w x=Some y /\ read_graph C y t /\
    read_graph (W.wired G w) (W.rho G w x) t.
Proof.
 destruct L as [_ [U [_ [_ [_ [_ [V _]]]]]] _ (ts&hs&vs&T&I&Free&F) _].
 destruct (F x a X A) as (y&Wxy&Y).
 destruct (@heads_view _ _ _ _ _ T Y) as (t&l&_&B&Incl).
 assert (D:incl l (W.names C)) by (intros j J;apply I,Incl;auto).
 exists y,t. split; [exact Wxy|]. split; [exists l;auto|].
 rewrite (@W.rho_step _ _ x y (proj1 V) Wxy).
 rewrite (@W.unchanged G w y (Free y (Incl y (contains B)))).
 eapply (@unchanged_view G w l t y V).
 - eapply (proj1 (transport _ _)); [exact B|].
   intros u M. destruct (W.part_right U u (D u M)) as [H J]. split;now symmetry.
 - intros u M. apply (W.either_side U u). right. apply D; auto.
 - intros u M. apply Free, Incl; auto.
Qed.

Lemma source_labels P p i (E:encoded P p i) a :
 In a (vars p) <-> exists x, In x (W.names P) /\ W.lbl P x=inr a.
Proof.
 destruct E as (l&V&N&_). split.
 - intro H. destruct (@port_exists _ _ _ _ a V H) as (x&X&A).
   exists x. split; [exact (Permutation_in x N X)|exact A].
 - intros (x&X&A). exact (proj2 (proj1 (leaves _) _ _ _ V x a
     (Permutation_in x (Permutation_sym N) X) A)).
Qed.

(* Coherence identifies the values of all occurrences with a given label
   in the left pattern, even though their target vertices are distinct. *)
Lemma choose_left K z p P C G w i o (L:inequality_side K z p P C G w i o) :
 exists theta:subst,
 (forall a, In a (vars p) -> chosen_value P C G w a (theta a)) /\
 (forall x a, In x (W.names P) -> W.lbl P x=inr a ->
   read_graph (W.wired G w) (W.rho G w x) (theta a)).
Proof.
 pose proof L as [E [U [_ [_ [_ [_ [_ [[_ Co] _]]]]]]] _ _ _].
 assert (T:forall a, In a (vars p) -> exists t, chosen_value P C G w a t).
 { intros a I. destruct (proj1 (source_labels E a) I) as (x&X&A).
   destruct (target_read L x X A) as (y&t&Wxy&H&H').
   exists t,x,y;auto. }
 destruct (@pick_values _ _ T) as [theta Values].
 exists theta; split;[exact Values|].
 intros x a X A. destruct (target_read L x X A) as (y&t&Wxy&Pre&Post).
 destruct (Values a (proj2 (source_labels E a) (ex_intro _ x (conj X A))))
    as (j&k&J&B&Wjk&Before&After).
 assert (Same:t=theta a).
 { eapply bisim_reads; [exact Post|exact After|]. apply Co.
   - apply (W.either_side U x); auto.
   - apply (W.either_side U j); auto.
   - unfold Sg.label. rewrite (proj1 (W.part_left U x X)),(proj1 (W.part_left U j J)).
     congruence.
   - unfold Sg.keep,W.keep. now rewrite Wxy.
   - unfold Sg.keep,W.keep. now rewrite Wjk. }
 now rewrite <- Same.
Qed.

(* Compatibility of the initial, separate contexts is enough to transfer
   the substitution. A right variable need only occur once on the left. *)
Lemma supply_right K z l r P Q C D G H w v j a theta
 (Good:good_rule l r) (R:inequality_side K z r Q D H v j a)
 (Agree:initial_agreement P Q C D w v)
 (Values:forall b, In b (vars l) -> chosen_value P C G w b (theta b)) :
 forall y b, In y (W.names Q) -> W.lbl Q y=inr b ->
    read_graph (W.wired H v) (W.rho H v y) (theta b).
Proof.
 intros y b Y B. destruct (target_read R y Y B) as (j'&t&V&Before&After).
 pose proof R as [E _ _ _ _].
 destruct (Values b (proj2 Good b (proj2 (source_labels E b) (ex_intro _ y (conj Y B)))))
    as (x&i&X&A&Wxi&Initial&_).
 assert (Same:theta b=t).
 { eapply bisim_reads;[exact Initial|exact Before|exact (Agree x y b X Y A B i j' Wxi V)]. }
 now rewrite Same.
Qed.

(* At a proper position the outer tree has one fresh sprout. Its wire
   resolves through the pattern head, including a variable right side. *)
Lemma read_frame K z C G (w:W.Board) i o t
 (V:W.valid G w)
 (J:incl (W.names C) (W.names G))
 (A:agree_on (shape C) (shape G) (W.names C))
 (Z:~In z (outside K))
 (F:frame_at K z C w i o)
 (R:read_graph (W.wired G w) (W.rho G w i) t) :
 read_graph (W.wired G w) (W.rho G w o) (fill K t).
Proof.
 rewrite <- (proj1 (one_hole K z t Z)).
 destruct K as [|a f K g].
 - simpl in F;subst o. simpl. unfold read,hole. destruct (Nat.eq_dec z z);auto;contradiction.
 - destruct F as (k&View&Incl&Wire).
   eapply (@subst_view G w k _ _ _ V).
   + eapply (proj1 (transport _ _)); [exact View|].
     intros x X; apply A,Incl;auto.
   + intros x X. apply J,Incl;auto.
   + intros x b X B. destruct (A x (Incl x X)) as [M E].
     change (W.lbl C x=W.lbl G x) in M.
     specialize (Wire x b X (eq_trans M B)).
     unfold read,hole. destruct (Nat.eq_dec b z).
     * rewrite (@W.rho_step _ _ x i (proj1 V) Wire);exact R.
     * rewrite (@W.unchanged G w x Wire).
       exists [x]. split.
       -- constructor; [exact B|]. simpl.
          assert (Ex:W.exits C x=[]) by
            exact (proj1 (proj1 (leaves _) _ _ _ View x b X (eq_trans M B))).
          change (W.exits C x=W.exits G x) in E. now rewrite <- E,Ex.
       -- intros u [<-|[]]. apply W.alive. split; [apply J,Incl;auto|exact Wire].
Qed.

Lemma read_instance K z p P C G w i o theta
 (L:inequality_side K z p P C G w i o) (Z:~In z (outside K))
 (Values:forall x b, In x (W.names P) -> W.lbl P x=inr b ->
    read_graph (W.wired G w) (W.rho G w x) (theta b)) :
 read_graph (W.wired G w) (W.rho G w o) (fill K (inst theta p)).
Proof.
 destruct L as [(l&T&N&_) [U [_ [_ [_ [_ [V _]]]]]] _ _ Frame].
 eapply read_frame;[exact V| | |exact Z|exact Frame|].
 - intros x X. apply (W.either_side U x);auto.
 - intros x X. destruct (W.part_right U x X) as [M E]. split;now symmetry.
 - eapply (@subst_view G w l p i theta V).
   + eapply (proj1 (transport _ _)); [exact T|].
     intros x X. destruct (W.part_left U x (Permutation_in x N X)) as [M E].
     split;now symmetry.
   + intros x X. apply (W.either_side U x). left;exact (Permutation_in x N X).
   + intros x b X B. pose proof (Permutation_in x N X) as J.
     apply Values; [exact J|]. now rewrite <- (proj1 (W.part_left U x J)).
Qed.

Lemma read_unique G i t s : read_graph G i s -> read_graph G i t -> s=t.
Proof.
 intros S T. eapply bisim_reads;[exact S|exact T|].
 eapply view_bisim;exact S.
Qed.

Theorem readback K z l r P Q C D G H w v i j o a s t :
 good_rule l r -> ~In z (outside K) ->
 inequality_side K z l P C G w i o ->
 inequality_side K z r Q D H v j a ->
 initial_agreement P Q C D w v ->
 read_graph (W.wired G w) (W.rho G w o) s ->
 read_graph (W.wired H v) (W.rho H v a) t ->
 exists theta, s=fill K (inst theta l) /\ t=fill K (inst theta r).
Proof.
 intros Good Z L R Agree S T.
 destruct (choose_left L) as [theta [Values VL]].
 pose proof (@supply_right _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Good R Agree Values) as VR.
 exists theta. split.
 - eapply read_unique;[exact S|exact (@read_instance _ _ _ _ _ _ _ _ _ theta L Z VL)].
 - eapply read_unique;[exact T|exact (@read_instance _ _ _ _ _ _ _ _ _ theta R Z VR)].
Qed.
