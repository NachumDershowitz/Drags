(* Demand and the sprout interface under arbitrary occurrence maps.
   Equal amounts of root loss need not occur at matched vertices. *)
From Coq Require Import List Arith Bool Lia.
Require Import Wiring Sharing Indexed Interface RootMaps Protocol NamedWeakening
 Sums Product FiniteStages Balance OccurrencePairing OccurrencePresent
 BlockLoads BlockStage BlockCounts OrderBridge.
Set Implicit Arguments.

Definition sprout_pairs L R a :=
 forall x y,0<mult a x y -> forall l,label L x=inr l <-> label R y=inr l.
Definition occurrence_balance L R a :=
 positions L R a /\ sprout_pairs L R a /\ forall l,toll L l=toll R l.

Lemma paired_label_mass L R a (d:graph_ok L) (e:graph_ok R)
 (P:positions L R a) (S:sprout_pairs L R a) l : fibre_mass L l=fibre_mass R l.
Proof.
 destruct (proj1 (pair_orders a d e) P) as [X [Y _]].
 unfold fibre_mass. rewrite (root_mass X),(root_mass Y).
 clear P X Y. induction a as [|[x y] a IH];auto.
 cbn [vsum map fst snd]. f_equal.
 - specialize (S x y (positive_pair ((x,y)::a) x y (or_introl eq_refl)) l). unfold marked,spr. destruct tag_eq,tag_eq;intuition congruence.
 - apply IH. intros u v M. apply S. apply positive_pair. right. exact (proj2 (count_occ_In pair_eq _ _) M).
Qed.

Lemma visible_occurs L R a (e:graph_ok R)
 (U:visible L) (F:occurrence_balance L R a) l : occurs L l -> occurs R l.
Proof.
 intros T. destruct (U l T) as [V|[x [[X M] K]]].
 - apply toll_pos in V. rewrite (proj2 (proj2 F)) in V.
   apply toll_pos in V. destruct V as [y [A B]]. exists y;split;auto. exact (incoming_live e _ A).
 - assert (P:In x (map fst a)).
   { apply (proj2 (count_occ_In Nat.eq_dec _ _)). rewrite (proj1 (proj1 F)).
     unfold val. rewrite (proj2 (has_iff L _) X). exact M. }
   apply in_map_iff in P. destruct P as [[v w] [A B]]. simpl in A;subst v.
   pose proof (positive_pair _ _ _ B) as Z.
   exists w;split;[exact (proj2 (@locations _ _ _ (proj1 F) x w Z))|].
   apply (proj1 (proj2 F) x w Z l);auto.
Qed.

Lemma reverse_balance L R a (M:occurrence_balance L R a) :
 occurrence_balance R L (transpose a).
Proof.
 destruct M as [[A B] [C D]]. split;[unfold positions;rewrite flip_fst,flip_snd;auto|].
 split;[intros x y;rewrite flip_count;intros; symmetry; apply C;auto|intros;symmetry;auto].
Qed.
Lemma balanced_input L R a (d:graph_ok L) (e:graph_ok R)
 (U:visible L) (V:visible R) (M:occurrence_balance L R a) :
 occurrence_face L R (map fst a) (map snd a).
Proof.
 split;[apply pair_orders;auto;exact (proj1 M)|].
 split;[intro l;split;[exact (@visible_occurs _ _ _ e U M l)|exact (@visible_occurs _ _ _ d V (reverse_balance M) l)]|].
 split;[intros l;rewrite <-!toll_pos,(proj2 (proj2 M));tauto|].
 intros x y;rewrite paired_block;apply (proj1 (proj2 M)).
Qed.


Lemma transfer_occurs L R C G H B V a (O:operation L R C G H B V a) l
 (F:occurs L l -> occurs R l) :
 occurs (output G B) l -> occurs (output H V) l.
Proof.
 intros [x [X A]]. apply wire_live in X. destruct X as [X J].
 change (label G x=inr l) in A.
 destruct (part_cases (proj1 (left_board O)) x X) as [T|T].
 - rewrite (proj2 (part_left (proj1 (left_board O)) _ T)) in A.
   destruct (F (ex_intro _ x (conj T A))) as [y [Y L0]].
   pose proof (proj1 (coordinated O x y T Y ltac:(congruence)) J) as K.
   destruct (after_wiring _ (right_board O) Y K) as [M N].
   exists y;split;congruence.
 - rewrite (proj2 (part_right (proj1 (left_board O)) _ T)) in A.
   destruct (part_right (proj1 (right_board O)) _ T) as [X0 D].
   exists x;split;[|change (label H x=inr l);congruence].
   apply wire_live. split;auto. pose proof (routing O x T).
   rewrite J in H0. destruct (V x);tauto.
Qed.
Lemma transfer_labels L R C G H B V a b
 (O:operation L R C G H B V a) (N:residual C G H B V a b)
 (F:sprout_pairs L R a) : sprout_pairs (output G B) (output H V) b.
Proof.
 intros x y M l. change (label G x=inr l <-> label H y=inr l).
 destruct (@trace_back _ _ _ _ _ _ _ N _ _ M) as [A|[U ->]].
 - destruct (@locations _ _ _ (pos O) x y A) as [X Y].
   rewrite (proj2 (part_left (proj1 (left_board O)) _ X)),(proj2 (part_left (proj1 (right_board O)) _ Y)).
   apply F;auto.
 - rewrite (proj2 (part_right (proj1 (left_board O)) _ U)),(proj2 (part_right (proj1 (right_board O)) _ U));reflexivity.
Qed.

(* Count also surviving variables with no predecessors. *)
Lemma surviving_variable G W a (g:graph_ok G) (w:Wiring.valid G W) (C:coherent G W)
 (U:occurs (output G W) a) :
 toll (output G W) a+fibre_mass (output G W) a=toll G a+fibre_mass G a.
Proof.
 destruct U as [s [S M]]. apply output_live in S. destruct S as [Y K].
 change (label G s=inr a) in M.
 rewrite (toll_pred a (output_ok g w)),(toll_pred a g).
 unfold fibre_mass,mass,weight. rewrite <- !vsum_add.
 change (Wiring.vsum (filter (keep W) (verts G))
    (fun x=>(if spr G a x then Wiring.pred (output G W) x else 0)+
            (if spr G a x then roots (output G W) x else 0))=
      Wiring.vsum (verts G) (fun x=>(if spr G a x then Wiring.pred G x else 0)+
            (if spr G a x then roots G x else 0))).
 rewrite vsum_filter. apply Wiring.vsum_ext;intros x X. unfold spr.
 destruct (tag_eq (label G x) (inr a)) as [L|N];[|now destruct (keep W x)].
 rewrite (proj1 C x s X Y ltac:(congruence)),K. apply pred_plus;auto.
 apply output_live. split;auto. now rewrite (proj1 C x s X Y ltac:(congruence)).
Qed.


Lemma toll_occurs D (d:graph_ok D) l : 0<toll D l -> occurs D l.
Proof.
 rewrite toll_pos. intros [x [A T]]. exists x;split;auto. exact (incoming_live d _ A).
Qed.
Theorem step_occurrence_balance L R C G H B V a b
 (O:operation L R C G H B V a) (N:residual C G H B V a b)
 (U:visible L) (V0:visible R) (M:occurrence_balance L R a) :
 occurrence_balance (output G B) (output H V) b /\
 occurrence_face (output G B) (output H V) (map fst b) (map snd b).
Proof.
 pose proof (balanced_input (left_good O) (right_good O) U V0 M) as F.
 pose proof (transfer_labels O N (proj1 (proj2 M))) as Z.
 assert (X:forall l,occurs (output G B) l <-> occurs (output H V) l).
 { intro l;split.
   - exact (transfer_occurs O (proj1 (proj1 (proj2 F) l))).
   - exact (transfer_occurs (exchange O) (proj2 (proj1 (proj2 F) l))). }
 destruct (left_board O) as [P [g [A [D _]]]],(right_board O) as [Q [h [J [E _]]]].
 pose proof (output_ok g A) as d. pose proof (output_ok h J) as e.
 assert (W:forall l,toll (output G B) l=toll (output H V) l).
 { intro l. destruct (Nat.eq_dec (toll (output G B) l) (toll (output H V) l)) as [T|T];auto.
   assert (K:occurs (output G B) l).
   { destruct (Nat.eq_dec (toll (output G B) l) 0).
     - apply X. eapply toll_occurs;[exact e|lia].
     - eapply toll_occurs;[exact d|lia]. }
   pose proof (surviving_variable g A D K) as W.
   pose proof (surviving_variable h J E (proj1 (X l) K)) as W'.
   rewrite (sum_mass l P),(sum_demand l P (left_good O) (common_good O)) in W.
   rewrite (sum_mass l Q),(sum_demand l Q (right_good O) (common_good O)) in W'.
   rewrite (paired_label_mass d e (identified N) Z l),
     (paired_label_mass (left_good O) (right_good O) (pos O) (proj1 (proj2 M)) l),
     (proj2 (proj2 M) l) in W. lia. }
 split;[split;[exact (identified N)|auto]|].
 split;[apply pair_orders;auto;exact (identified N)|]. split;auto.
 split;[intros l;rewrite <- !toll_pos,W;tauto|].
 intros x y. rewrite paired_block. apply Z.
Qed.


Require Import Reconstruction PatternBalance.
Lemma generated_visible G (d:graph_ok G) (P:from_roots G) : visible G.
Proof.
 assert (R:forall x, reached G (support G) x -> live G x).
 { intros x X. induction X.
   - exact (proj1 (proj1 (support_ok _ _) H)).
   - exact (closed_args d _ _ IHX H). }
 intros a [x [X L]]. destruct (P x X) as [x I|u x U I].
 - right;exists x;split;auto. now apply support_ok.
 - left;exists x;split;auto. apply in_flat_map. exists u;split;auto. exact (R u U).
Qed.
Definition unrooted_at G l := forall x,rooted G x -> label G x<>inr l.
Lemma rooted_match L R a (N:positions L R a) (Z:sprout_pairs L R a) l :
 unrooted_at L l -> unrooted_at R l.
Proof.
 intros U y [Y R0] K.
 assert (P:In y (map snd a)).
 { apply (proj2 (count_occ_In Nat.eq_dec _ _)). rewrite (proj2 N).
   unfold val. rewrite (proj2 (has_iff R _) Y). exact R0. }
 apply in_map_iff in P. destruct P as [[v w] [A B]]. simpl in A;subst w.
 pose proof (positive_pair _ _ _ B) as M.
 apply (U v);[|apply (Z v y M l);auto].
 pose proof (proj1 (@locations _ _ _ N v y M)) as V. split;auto.
 assert (Q:0<val L v).
 { rewrite <- (proj1 N). apply (proj1 (count_occ_In Nat.eq_dec _ _)).
   exact (in_map fst _ _ B). }
 unfold val in Q. rewrite (proj2 (has_iff L _) V) in Q. auto.
Qed.
Theorem balanced_parameters L R C G H B V a b
 (O:operation L R C G H B V a) (N:residual C G H B V a b)
 (U:from_roots L) (V0:from_roots R) (M:occurrence_balance L R a) l :
 toll (output G B) l=toll (output H V) l /\
 (unrooted_at (output G B) l <-> unrooted_at (output H V) l).
Proof.
 destruct (step_occurrence_balance O N (generated_visible (left_good O) U)
   (generated_visible (right_good O) V0) M) as [A _].
 destruct (reverse_balance A) as [P [Q _]],A as [S [T F]].
 split;auto. split;[exact (@rooted_match _ _ _ S T l)|exact (@rooted_match _ _ _ P Q l)].
Qed.

