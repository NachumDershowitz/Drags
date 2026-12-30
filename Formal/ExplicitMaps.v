(* Explicit maps for Section 7.4. Maps are total functions, but agreement,
   inversion and composition are required only on rooted vertices. *)
From Coq Require Import List Arith Permutation.
Require Import Sharing Indexed ChurchRosser RootMaps.
Require QuotientBoard.
Set Implicit Arguments.

Definition fibre_map D E f :=
 Permutation (map f (support D)) (support E) /\
 forall x,rooted D x -> roots D x=roots E (f x).
Definition inverse D f := QuotientBoard.preimage (support D) f.
Definition mapped_sharing D E f :=
 fibre_map D E f /\ equal_values D E /\
 forall x, rooted D x -> bisim D E x (f x).

Lemma fibre_at D E f (B:fibre_map D E f) x (X:rooted D x) : rooted E (f x).
Proof.
 apply support_ok. eapply Permutation_in;[exact (proj1 B)|].
 apply in_map,support_ok;auto.
Qed.
Lemma fibre_onto D E f (B:fibre_map D E f) y (Y:rooted E y) :
 exists x,rooted D x /\ f x=y.
Proof.
 apply support_ok in Y. apply (Permutation_in y (Permutation_sym (proj1 B))) in Y.
 apply in_map_iff in Y as [x [<- X]]. apply support_ok in X. exists x;auto.
Qed.
Lemma undo_fibre D (E:named) f (B:fibre_map D E f) x (X:rooted D x) :
 inverse D f (f x)=x.
Proof.
 apply QuotientBoard.preimage_at.
 - eapply Permutation_NoDup;[exact (Permutation_sym (proj1 B))|].
   apply NoDup_filter, (once (well E)).
 - now apply support_ok.
Qed.
Lemma redo_fibre D (E:named) f (B:fibre_map D E f) y (Y:rooted E y) :
 rooted D (inverse D f y) /\ f (inverse D f y)=y.
Proof.
 destruct (fibre_onto B Y) as [x [X <-]]. rewrite (undo_fibre E B X);auto.
Qed.
Lemma carry_distinct (D E:named) f (B:fibre_map D E f) :
 forall x y,rooted E x -> rooted E y ->
 name D (inverse D f x)=name D (inverse D f y) -> x=y.
Proof.
 intros x y X Y K. destruct (redo_fibre E B X) as [U I],(redo_fibre E B Y) as [V J].
 pose proof (distinct D U V K). congruence.
Qed.
Definition carry (D E:named) {f} (B:fibre_map D E f) :=
 @Named E (fun y=>name D (inverse D f y)) (well E) (carry_distinct D E B).
Arguments carry D E {f} B.
Theorem carry_map (D E:named) f (B:fibre_map D E f) : root_map D (carry D E B) f.
Proof.
 split;[exact (proj1 B)|]. intros x X. split;[|apply B;auto].
 cbn [carry name];now rewrite (undo_fibre E B X).
Qed.
Lemma forget_names D E f (B:root_map D E f) : fibre_map D E f.
Proof.
 split;[apply B|intros x X;exact (proj2 (proj2 B _ X))].
Qed.
Lemma root_at D E f (B:root_map D E f) x (X:rooted D x) :
 mates D E x (f x).
Proof.
 split;auto. split;[exact (fibre_at (forget_names B) X)|apply B;auto].
Qed.
Lemma root_alignment D E f (B:root_map D E f) : aligned D E.
Proof.
 split;[intros x X;exists (f x);apply root_at;auto|].
 intros y Y. destruct (fibre_onto (forget_names B) Y) as [x [X <-]].
 exists x;apply root_at;auto.
Qed.
Lemma root_unique D E f g (B:root_map D E f) (C:root_map D E g) x (X:rooted D x) :
 f x=g x.
Proof. exact (mate_unique (root_at B X) (root_at C X)). Qed.
Lemma root_from D E f (A:aligned D E)
 (K:forall x,rooted D x -> mates D E x (f x)) : root_map D E f.
Proof.
 split;[|intros x X;exact (proj2 (proj2 (K x X)))].
 rewrite (map_ext_in f (transport D E));[exact (proj1 (proj1 (fibre_bijection _ _) A))|].
 intros x X. apply support_ok in X. exact (mate_unique (K x X) (per_root A X)).
Qed.
Lemma mapped_iff D E f (B:root_map D E f) :
 indexed D E <-> mapped_sharing D E f.
Proof.
 split.
 - intros [H [_ K]]. split;[exact (forget_names B)|]. split;auto. intros;apply K,root_at;auto.
 - intros [_ [H K]]. split;auto. split;[exact (root_alignment B)|].
   intros x y M. rewrite (mate_unique M (root_at B (proj1 M))). apply K,M.
Qed.
Lemma root_identity D : root_map D D (fun x=>x).
Proof. split;[rewrite map_id;apply Permutation_refl|auto]. Qed.
Lemma root_ext D E f g (B:root_map D E f)
 (K:forall x,rooted D x -> g x=f x) : root_map D E g.
Proof.
 apply root_from;[exact (root_alignment B)|].
 intros x X;rewrite (K x X);exact (root_at B X).
Qed.
Lemma root_compose D E F f g (B:root_map D E f) (C:root_map E F g) :
 root_map D F (fun x=>g (f x)).
Proof.
 split.
 - rewrite <-map_map. eapply Permutation_trans;[apply Permutation_map;exact (proj1 B)|apply C].
 - intros x X. pose proof (root_at B X) as M.
   exact (proj2 (proj2 (mate_cat M (root_at C (proj1 (proj2 M)))))).
Qed.
Lemma root_inverse D E f (B:root_map D E f) :
 root_map E D (inverse D f).
Proof.
 apply root_from.
 - destruct (root_alignment B) as [S T]. split.
   + intros y Y;destruct (T _ Y);eauto using mate_rev.
   + intros x X;destruct (S _ X);eauto using mate_rev.
 - intros y Y. destruct (fibre_onto (forget_names B) Y) as [x [X <-]].
   rewrite (undo_fibre E (forget_names B) X). exact (mate_rev (root_at B X)).
Qed.
Lemma root_iso (D E:named) f (R:equimorphism D E f)
 (H:forall x,rooted D x -> name D x=name E (f x)) :
 root_map D E f.
Proof.
 apply root_from.
 - exact (proj1 (proj2 (rename_index (ex_intro _ f (conj R H))))).
 - intros x X. pose proof (proj1 (proj2 (proj2 R x (proj1 X)))) as K.
   split;auto. split;[split|auto].
   + exact (proj1 (proj2 (bisim_step (equimorphism_rel R (well D) _ (proj1 X))))).
   + rewrite <-K;apply X.
Qed.

(* A direct step carries the residual map of the extension through
   the two equimorphisms. Sharing itself has the specified map. *)
Definition map_step (rules:Rel named) (D E:named) f :=
 root_map D E f /\
 (mapped_sharing D E f \/
  exists L R P Q i j, rules L R /\ plug L R P Q /\
    equimorphism D P i /\ root_map D P i /\
    equimorphism E Q j /\ root_map E Q j /\
    forall x,rooted D x -> j (f x)=transport P Q (i x)).
Lemma step_forward rules D E f : map_step rules D E f -> named_steps rules D E.
Proof.
 intros [F [H|[L [R [P [Q [i [j [K [B [I [N [J [M _]]]]]]]]]]]]]].
 - left;exact (proj2 (mapped_iff F) H).
 - right;exists L,R,P,Q;split;auto. split;auto. split.
   + exists i;split;auto. intros x X;exact (proj1 (proj2 N _ X)).
   + exists j;split;auto. intros x X;exact (proj1 (proj2 M _ X)).
Qed.
Lemma step_backward rules D E :
 named_steps rules D E -> exists f,map_step rules D E f.
Proof.
 intros [H|[L [R [P [Q [K [B [[i [I N]] [j [J M]]]]]]]]]].
 - exists (transport D E).
   pose proof (proj1 (fibre_bijection _ _) (proj1 (proj2 H))) as T.
   split;auto. left;exact (proj1 (mapped_iff T) H).
 - assert (A:aligned P Q).
   { destruct B as [C [G [G' [W [V [eta B]]]]]]. exact (residual B). }
   pose proof (root_iso D P I N) as I'.
   pose proof (root_iso E Q J M) as J'.
   pose proof (root_compose I' (proj1 (fibre_bijection _ _) A)) as H.
   exists (fun x=>inverse E j (transport P Q (i x))).
   split;[exact (root_compose H (root_inverse J'))|].
   right. exists L,R,P,Q,i,j. split;auto. split;auto. split;auto. split;auto. split;auto.
   split;auto. intros x X.
   exact (proj2 (redo_fibre Q (forget_names J') (proj1 (proj2 (root_at H X))))).
Qed.

Lemma step_iff rules D E f :
 map_step rules D E f <-> named_steps rules D E /\ root_map D E f.
Proof.
 split;[intros H;split;[eapply step_forward;exact H|apply H]|].
 intros [H F]. destruct (step_backward H) as [g [G [S|S]]];split;auto.
 - left. exact (proj1 (mapped_iff F) (proj2 (mapped_iff G) S)).
 - right. destruct S as [L [R [P [Q [i [j [K [B [I [N [J [M T]]]]]]]]]]]].
   exists L,R,P,Q,i,j. split;auto. split;auto. split;auto. split;auto. split;auto.
   split;auto. intros x X. rewrite (root_unique F G X);auto.
Qed.

Inductive walk (rules:Rel named) : named -> named -> (nat->nat) -> Prop :=
| empty_walk (D:named) f :
    (forall x,rooted D x -> f x=x) -> walk rules D D f
| add_step D E P f g h :
    map_step rules D E f -> walk rules E P g ->
    (forall x,rooted D x -> h x=g (f x)) -> walk rules D P h.

Lemma walk_path rules D P f :
 walk rules D P f -> path (named_steps rules) D P /\ root_map D P f.
Proof.
 induction 1 as [D h H|D E P f g h K W [L R] H].
 - split;[apply stay|]. exact (root_ext h (root_identity D) H).
 - split;[eapply go;[exact (step_forward K)|exact L]|].
   exact (root_ext h (root_compose (proj1 K) R) H).
Qed.
Lemma path_map rules D P (T:path (named_steps rules) D P) :
 exists alpha,walk rules D P alpha.
Proof.
 induction T as [D|D E P K R [g G]].
 - exists (fun x=>x);constructor;auto.
 - destruct (step_backward K) as [f F]. exists (fun x=>g (f x)).
   eapply add_step;[exact F|exact G|auto].
Qed.
Lemma walk_ext rules D P f h (W:walk rules D P f)
 (K:forall x,rooted D x -> h x=f x) :
 walk rules D P h.
Proof.
 destruct W as [D f F|D E P a b f A B F].
 - constructor;intros x X. rewrite (K x X);auto.
 - eapply add_step;[exact A|exact B|]. intros x X;rewrite (K x X);auto.
Qed.
Theorem walk_iff rules D P alpha :
 walk rules D P alpha <-> path (named_steps rules) D P /\ root_map D P alpha.
Proof.
 split;[apply walk_path|]. intros [T F]. destruct (path_map T) as [g G].
 eapply walk_ext;[exact G|]. intros x X. exact (root_unique F (proj2 (walk_path G)) X).
Qed.
Lemma walk_compose rules D E P alpha beta :
 walk rules D E alpha -> walk rules E P beta ->
 walk rules D P (fun x=>beta (alpha x)).
Proof.
 intros A B. apply walk_path in A as [I F]. apply walk_path in B as [J G].
 apply walk_iff;split;[exact (chain I J)|exact (root_compose F G)].
Qed.

(* At a join, read the first path backwards, cross the given map,
   and follow the second path. *)
Definition map_join (rules:Rel named) (D E:named) (f:nat->nat) :=
 exists P Q alpha beta, walk rules D P alpha /\ walk rules E Q beta /\
   mapped_sharing P Q (fun x=>beta (f (inverse D alpha x))).
Lemma joining_map D E P Q f alpha beta
 (F:root_map D E f) (A:root_map D P alpha) (B:root_map E Q beta) :
 root_map P Q (fun x=>beta (f (inverse D alpha x))).
Proof. exact (root_compose (root_compose (root_inverse A) F) B). Qed.
Theorem join_iff rules D E f (F:root_map D E f) :
 named_joins rules D E <-> map_join rules D E f.
Proof.
 split.
 - intros [P [Q [I [J K]]]]. destruct (path_map I) as [a A],(path_map J) as [b B].
   exists P,Q,a,b. split;auto. split;auto.
   exact (proj1 (mapped_iff (joining_map F (proj2 (walk_path A)) (proj2 (walk_path B)))) K).
 - intros [P [Q [a [b [A [B K]]]]]].
   destruct (walk_path A) as [I H],(walk_path B) as [J R].
   exists P,Q;split;auto. split;auto. exact (proj2 (mapped_iff (joining_map F H R)) K).
Qed.
Theorem carry_join rules (D E:named) f (B:fibre_map D E f) :
 named_joins rules D (carry D E B) <-> map_join rules D (carry D E B) f.
Proof. apply join_iff,carry_map. Qed.

Definition map_confluence (rules:Rel named) :=
 forall D P Q alpha beta,walk rules D P alpha -> walk rules D Q beta ->
 map_join rules P Q (fun x=>beta (inverse D alpha x)).
Theorem confluence_maps rules :
 modulo_confluence renaming indexed plug rules <-> map_confluence rules.
Proof.
 split.
 - intros C D P Q a b A B. destruct (walk_path A) as [I U],(walk_path B) as [J V].
   apply (proj1 (join_iff rules (root_compose (root_inverse U) V))).
   exact (C D P Q I J).
 - intros C D P Q I J. destruct (path_map I) as [a A],(path_map J) as [b B].
   pose proof (root_compose (root_inverse (proj2 (walk_path A))) (proj2 (walk_path B))) as H.
   exact (proj2 (join_iff rules H) (C D P Q a b A B)).
Qed.
