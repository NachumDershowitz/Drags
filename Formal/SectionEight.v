(* Theorem 93 and Lemma 94 of the inequality-switchboard revision.
   These proofs use the ordinary application relation and the original
   compatibility definition. An arbitrary predicate represents a rule set. *)
From Coq Require Import List Arith Lia Sorting.Permutation.
Require Import Terms TermsForward TermBridge MaxCopies StockModel StockBridge
 StockTargets StockWiring StockBuild ForestResult BoardConverse LiteralRule.
Require Submission SumFamily.
Import TermDrag NamedTrees ListNotations.
Set Implicit Arguments.

Definition rules := tree -> tree -> Prop.
Definition system (ar:nat->nat) (P:rules) :=
 forall l r, P l r -> good_rule l r /\ ranked ar l /\ ranked ar r.
Definition term_at (P:rules) pos s t :=
 exists l r K (theta:subst), P l r /\ position K=pos /\
   s=fill K (inst theta l) /\ t=fill K (inst theta r).
Definition translation ar (P:rules) : Submission.assertions :=
 fun L R eta => exists l r, P l r /\ literal_rule ar l r L R eta.

(* No residual is discarded. D is precisely the subdrag at the selected
   head. E is an iterated disjoint sum of the remaining term trees. *)
Definition with_unused G t i us (w:W.Board) c :=
 exists D E hs, encoded D t i /\ disjoint_tree_sum us hs E /\
   disjoint_forest_sum D E G /\
   (forall x, Sg.live D x <-> x=i \/ path G i x) /\ spare_at w c hs.
Lemma split_output G t i us hs w c : spare_at w c hs ->
 forest_encoded G (join t (kids us)) (i::hs) -> with_unused G t i us w c.
Proof.
 intros Remaining F. destruct (forest_split F) as (D&E&X&Y&T&M).
 exists D,E,hs. split;auto. split;[exact (forest_sum _ Y)|auto].
Qed.

(* A step witnessed by the actual extensions, before selecting the two
   readings. The two contexts may have different vertex names. *)
Record boards_at K z l r L R C D G H w v i j o a : Prop := {
 hole_fresh : ~ In z (outside K);
 left_context_ok : Sg.graph_ok C;
 left_board : inequality_side K z l L C G w i o;
 right_board : inequality_side K z r R D H v j a;
 agreements73 : exists k eta, Sg.compatible_context L R C D w v k eta
}.

(* Make the supply restrictions explicit in the conclusion, including
   passivity, freshness and membership of every target in this very stock. *)
Definition uses_stock A K z stock c m p q u d C w v :=
 (forall x, In x m -> w x=None /\ v x=None) /\
 (forall t, In t stock -> ~In z (vars t)) /\
 ~In z (vars p) /\ ~In z (vars q) /\
 exists b:table,
   (forall a, In a (vars p) \/ In a (vars q) -> exists t, b a=Some t) /\
   (forall a, In a (outside K) \/ (exists t, In t stock /\ In a (vars t)) -> b a=None) /\
   assigned_values A u b w C c /\ assigned_values A d b v C c.

(* A single full witness, recording both the chosen rule and every unused
   component of the one stock. The root case contributes no outer tree. *)
Definition constructed ar (P:rules) pos s t :=
 exists l r K (theta:subst) n z A o k i j u d stock c m G H w v us vs,
 let C:=ambient A K o k c m in
 let L:=graph A [i] u in let R:=graph A [j] d in
 let x:=entry K o i in let y:=entry K o j in
 P l r /\ position K=pos /\
 s=fill K (inst theta l) /\ t=fill K (inst theta r) /\
 stock=map theta (stock_labels l r) /\
 us=map theta (spare_labels l r l) /\ vs=map theta (spare_labels l r r) /\
 (forall b, count_occ Nat.eq_dec (stock_labels l r) b =
             Nat.max (occ l b) (occ r b)) /\
 views A (above K (fill K (spr z)) (kids stock))
         (partK K [o]++c) (partK K k++m) /\
 W.Good ar C /\
 uses_stock A K z stock c m (inst (renameN n) l) (inst (renameN n) r) u d C w v /\
 boards_at K z (inst (renameN n) l) (inst (renameN n) r) L R C C G H w v i j x y /\
 omitted A w stock c m us /\ omitted A v stock c m vs /\
 with_unused (W.wired G w) s (W.rho G w x) us w c /\
 with_unused (W.wired H v) t (W.rho H v y) vs v c /\
 application ar (literal_rule ar l r) (W.wired G w) (W.wired H v) /\
 application ar (translation ar P) (W.wired G w) (W.wired H v).

Lemma included_rule ar (P:rules) l r X Y : P l r ->
 application ar (literal_rule ar l r) X Y ->
 application ar (translation ar P) X Y.
Proof.
 intros Membership (L&R&C&D&G&H&w&v&eta&k&Rule&Rest).
 exists L,R,C,D,G,H,w,v,eta,k. split;[|exact Rest].
 clear Rest. induction Rule as [U V Basis|U V f Step IH Inj].
 - apply Submission.original. destruct Basis as (mu&Map&Orig).
   exists mu; split;auto. exists l,r;auto.
 - apply Submission.variant;auto.
Qed.

Lemma ranked_stock ar K theta l r z :
 ranked ar (fill K (inst theta l)) ->
 franked ar (above K (fill K (spr z)) (kids (map theta (stock_labels l r)))).
Proof.
 intro S.
 assert (Outer:ranked ar (fill K (spr z))) by (eapply ranked_fill;[exact S|exact I]).
 assert (Copies:franked ar (kids (map theta (stock_labels l r)))).
 { apply ranked_kids, Forall_forall. intros t H.
   apply in_map_iff in H as (a&<-&A).
   apply (@ranked_value ar theta l a);[eapply ranked_hole;exact S|].
   apply (proj1 (nodup_In Nat.eq_dec _ _));eapply copies_support;exact A. }
 destruct K;[exact Copies|exact (conj Outer Copies)].
Qed.

Theorem Theorem93 ar P pos s t :
 system ar P -> ranked ar s -> term_at P pos s t -> constructed ar P pos s t.
Proof.
 intros Well Rank (l&r&K&theta&InP&<-&->&->).
 destruct (Well l r InP) as (OK&RankL&RankR).
 destruct (make_stock_exact l r K theta OK) as
   (n&z&b&stock&us&vs&Lval&Rval&Bound&Clean&Z&Zp&Zq&Zs&ML&MR&Stock&LU&RU).
 set (p:=inst (renameN n) l) in *.
 set (q:=inst (renameN n) r) in *.
 destruct (allocate_parts (fill K (spr z)) p q stock) as
   (A&o&i&j&k&u&d&c&m&ND&Outer&Left&Right&Supply).
 assert (NL:NoDup (k++u++m)).
 { rewrite app_assoc. apply (omit (k++u) d m). now rewrite <-app_assoc. }
 assert (NR:NoDup (k++d++m)) by (apply (omit k u (d++m));auto).
 destruct (@realize_one A K z o k p i u b stock c m us Outer Left Supply NL Z
    (fun a I=>Bound a (or_introl I)) Clean Zp Zs ML) as
    (G&w&hs&LB&Values&Hole&Unused&Off&RemL&OutL).
 destruct (@realize_one A K z o k q j d b stock c m vs Outer Right Supply NR Z
    (fun a I=>Bound a (or_intror I)) Clean Zq Zs MR) as
    (H&v&hs'&RB&Values'&Hole'&Unused'&Off'&RemR&OutR).
 set (C:=ambient A K o k c m) in *.
 set (L:=graph A [i] u) in *.
 set (R:=graph A [j] d) in *.
 pose proof (above_views K Outer Supply) as ViewC.
 assert (NC:NoDup (partK K k++m)) by (apply cutD;exact (omit k u m NL)).
 assert (OkC:Sg.graph_ok C) by exact (forest_ok ViewC NC).
 assert (GoodC:W.Good ar C).
 { apply (@views_good ar _ _ _ _ ViewC NC). rewrite Stock. exact (@ranked_stock ar K theta l r z Rank). }
 destruct (proj1 (nd_parts _ _) ND) as [_ [Ud _]].
 destruct (proj1 (nd_parts _ _) Ud) as [Nu [D0 Sep]].
 destruct (proj1 (nd_parts _ _) D0) as [Nd _].
 assert (Dis:forall x,Sg.live L x -> ~Sg.live R x).
 { intros x X Y. apply (Sep x X),in_app_iff;auto. }
 assert (GoodL:W.Good ar L).
 { apply (@view_good ar A p i u Left Nu). exact (@ranked_rename ar (Nat.add n) l RankL). }
 assert (GoodR:W.Good ar R).
 { apply (@view_good ar A q j d Right Nd). exact (@ranked_rename ar (Nat.add n) r RankR). }
 assert (Domains:forall x, Sg.live C x -> (w x=None <-> v x=None)).
 { intros x X. change (In x (partK K k++m)) in X.
   apply in_app_iff in X as [X|X].
   - rewrite (Hole x X),(Hole' x X);tauto.
   - rewrite (Unused x X),(Unused' x X);tauto. }
 assert (Matches:context_agreements L R C w v).
 { intros x y a X Y F T.
   destruct (Values x a X F) as (h&tx&_&Wh&Bx&Rx).
   destruct (Values' y a Y T) as (h'&ty&_&Vh&By&Ry).
   assert (ty=tx) by congruence. subst ty. right. exists h,h'.
   split;auto. split;auto. exact (view_bisim Rx Ry). }
 pose proof (pattern_tree _ _ _ _ _ _ _ _ _ LB) as EncL.
 pose proof (pattern_tree _ _ _ _ _ _ _ _ _ RB) as EncR.
 pose proof (legal_extension _ _ _ _ _ _ _ _ _ LB) as PL.
 pose proof (legal_extension _ _ _ _ _ _ _ _ _ RB) as PR.
 assert (Step:application ar (literal_rule ar l r) (W.wired G w) (W.wired H v)).
 { apply ordinary_iff_literal. exact (@ordinary_application ar l r (Nat.add n)
     L R C G H w v i j ltac:(intros;lia) EncL EncR Dis GoodL GoodR GoodC PL PR Domains Matches). }
 assert (Pair:boards_at K z p q L R C C G H w v i j (entry K o i) (entry K o j)).
 { constructor;auto. exists (fun x=>x),(fun _=>j).
   exact (identity_context (operation_tree EncL EncR OkC
      (proj1 (tree_board EncL G w OkC) PL)
      (proj1 (tree_board EncR H v OkC) PR) Domains Matches)). }
 rewrite Lval in OutL. rewrite Rval in OutR.
 exists l,r,K,theta,n,z,A,o,k,i,j,u,d,stock,c,m,G,H,w,v,us,vs.
 split;[exact InP|]. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 split;[exact Stock|]. split;[exact LU|]. split;[exact RU|].
 split;[intro a;exact (proj1 (max_copy_counts l r OK a))|].
 split;[exact ViewC|]. split;[exact GoodC|]. split.
 { split;[intros;split;auto|]. split;[exact Zs|]. split;[exact Zp|]. split;[exact Zq|].
   exists b. split;[exact Bound|]. split;[exact Clean|]. exact (conj Values Values'). }
 split;[exact Pair|].
 split;[exact Off|]. split;[exact Off'|].
 split;[apply (split_output us RemL OutL)|]. split;[apply (split_output vs RemR OutR)|].
 split;[exact Step|exact (@included_rule ar P l r _ _ InP Step)].
Qed.

(* The converse is stated without the forward construction, without
   counting, and without assuming that the outputs are single trees.
   Each reading starts at the resolved designated head. *)
Definition read_at (P:rules) pos s t :=
 exists l r K z (f:nat->nat) L R C D G H w v i j o a,
   P l r /\ position K=pos /\ (forall x y,f x=f y -> x=y) /\
   boards_at K z (inst (renamed_var f) l) (inst (renamed_var f) r)
        L R C D G H w v i j o a /\
   read_graph (W.wired G w) (W.rho G w o) s /\
   read_graph (W.wired H v) (W.rho H v a) t.

Theorem Lemma94 ar P pos s t :
 system ar P -> read_at P pos s t -> term_at P pos s t.
Proof.
 intros Well (l&r&K&z&f&L&R&C&D&G&H&w&v&i&j&o&a&Mem&At&Inj&Boards&S&T).
 destruct Boards as [Fresh Ok Left Right [k [eta Compat]]].
 pose proof (@transfer_agreement L R C D w v k eta Ok Compat) as Match.
 pose proof (preserves_rule (renamed_var f) (proj1 (Well l r Mem))) as Rule.
 destruct (@readback K z _ _ L R C D G H w v i j o a s t Rule Fresh Left Right Match S T)
   as (sigma&U&V).
 rewrite (proj1 (TermDrag.comp (renamed_var f) sigma)) in U,V.
 exists l,r,K,(fun x=>sigma (f x)). auto.
Qed.

Lemma read_main G t i us w c : with_unused G t i us w c -> read_graph G i t.
Proof.
 intros (D&E&hs&[l [V [N _]]]&_&[_ [Union _]]&_).
 exists l. split.
 - eapply (proj1 (transport _ _));[exact V|].
   intros x X. destruct (W.part_left Union x (Permutation_in x N X)) as [A B].
   split;now symmetry.
 - intros x X. apply (W.either_side Union x);left;exact (Permutation_in x N X).
Qed.

Lemma recover_boards ar P pos s t : constructed ar P pos s t -> read_at P pos s t.
Proof.
 intros (l&r&K&theta&n&z&A&o&k&i&j&u&d&stock&c&m&G&H&w&v&us&vs&
   InP&At&_&_&_&_&_&_&_&_&_&B&_&_&S&T&_).
 exists l,r,K,z,(Nat.add n),(graph A [i] u),(graph A [j] d),
   (ambient A K o k c m),(ambient A K o k c m),G,H,w,v,i,j,(entry K o i),(entry K o j).
 split;auto. split;auto. split;[intros;lia|]. split;[exact B|].
 split;[apply (read_main S)|apply (read_main T)].
Qed.

Theorem correspondence ar P pos s t :
 system ar P -> ranked ar s -> (term_at P pos s t <-> read_at P pos s t).
Proof.
 intros Valid Rank. split.
 - intro T;apply (@recover_boards ar). exact (@Theorem93 ar P pos s t Valid Rank T).
 - apply (@Lemma94 ar P pos s t Valid).
Qed.

(* Entry point when a step is presented with the named rule instances
   of the general rewriting development. Recover the literal rule and
   its simultaneous renaming from that derivation. *)
Require TreeIso Indexed QuotientBoard.
Lemma translated_instance ar P L R :
 Submission.instances (translation ar P) L R ->
 exists l r f i j, P l r /\ (forall x y, f x=f y -> x=y) /\
 encoded (Indexed.graph_of L) (inst (renamed_var f) l) i /\
 encoded (Indexed.graph_of R) (inst (renamed_var f) r) j.
Proof.
 intro J.
 assert (B:exists l r, P l r /\ Submission.instances (literal_rule ar l r) L R).
 { induction J as [U V Original|U V f Step IH Inj].
   - destruct Original as (mu&Root&l&r&Mem&Lit). exists l,r. split;auto.
     apply Submission.original. exists mu;auto.
   - destruct IH as (l&r&Mem&Base). exists l,r. split;auto. apply Submission.variant;auto. }
 destruct B as (l&r&Mem&Rule).
 apply literal_in_ordinary,ordinary_variants in Rule.
 destruct Rule as (mu&N&f&i&j&Inj&U&V&_). exists l,r,f,i,j;auto.
Qed.

Theorem Lemma94_instances ar P K z p q (L R:Indexed.named) C D G H w v i j o a s t :
 system ar P -> Submission.instances (translation ar P) L R ->
 boards_at K z p q (Indexed.graph_of L) (Indexed.graph_of R) C D G H w v i j o a ->
 read_graph (W.wired G w) (W.rho G w o) s ->
 read_graph (W.wired H v) (W.rho H v a) t ->
 term_at P (position K) s t.
Proof.
 intros Well Step B S T.
 destruct (translated_instance Step) as (l&r&f&i'&j'&Mem&Inj&U&V).
 pose proof B as [_ _ [X _ _ _ _] [Y _ _ _ _] _].
 assert (p=inst (renamed_var f) l) by
   (apply (TreeIso.equimorphic_iff X U);apply QuotientBoard.equimorphic_refl).
 assert (q=inst (renamed_var f) r) by
   (apply (TreeIso.equimorphic_iff Y V);apply QuotientBoard.equimorphic_refl).
 subst p q. apply (@Lemma94 ar P _ _ _ Well).
 exists l,r,K,z,f,(Indexed.graph_of L),(Indexed.graph_of R),C,D,G,H,w,v,i,j,o,a.
 split;auto.
Qed.
