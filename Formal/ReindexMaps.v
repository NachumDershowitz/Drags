(* Auxiliary root names can be replaced independently of a derivation.
   Correspondence of fibres, including at the middle of a composition,
   is the only constraint. *)
Require Import Sharing Indexed ChurchRosser RootMaps Independent ExplicitMaps
 MappedCongruence Submission.
Set Implicit Arguments.

Record same_pair (D E X Y:named) : Prop := {
 source : graph_of X=graph_of D;
 destination : graph_of Y=graph_of E;
 same_mates : forall x y,mates D E x y <-> mates X Y x y
}.
Local Lemma pair_rev D E X Y (B:same_pair D E X Y) : same_pair X Y D E.
Proof.
 constructor;[symmetry;apply (source B)|symmetry;apply (destination B)|].
 intros x y;symmetry;apply B.
Qed.
Local Lemma swap_pair D E X Y (B:same_pair D E X Y) : same_pair E D Y X.
Proof.
 constructor;[apply (destination B)|apply (source B)|].
 intros x y;split;intro M.
 - exact (mate_rev (proj1 (same_mates B y x) (mate_rev M))).
 - exact (mate_rev (proj2 (same_mates B y x) (mate_rev M))).
Qed.
Local Lemma pair_by_map (D E X Y:named) f
 (A:graph_of X=graph_of D) (C:graph_of Y=graph_of E)
 (F:root_map D E f) (G:root_map X Y f) : same_pair D E X Y.
Proof.
 constructor;auto. intros x y;split;intro M.
 - rewrite (mate_unique M (root_at F (proj1 M))). apply root_at;auto. rewrite A;apply M.
 - rewrite (mate_unique M (root_at G (proj1 M))). apply root_at;auto. rewrite <-A;apply M.
Qed.
Local Lemma pair_aligned D E X Y (B:same_pair D E X Y) (H:aligned D E) : aligned X Y.
Proof.
 split.
 - intros x M. rewrite (source B) in M. destruct (proj1 H _ M) as [y N].
   exists y. apply B;auto.
 - intros y M. rewrite (destination B) in M. destruct (proj2 H _ M) as [x N].
   exists x. apply B;auto.
Qed.
Local Lemma pair_map D E X Y (B:same_pair D E X Y) f (F:root_map D E f) :
 root_map X Y f.
Proof.
 apply root_from;[exact (pair_aligned B (root_alignment F))|].
 intros x M. apply B. rewrite (source B) in M. exact (root_at F M).
Qed.
Local Lemma pair_index D E X Y (B:same_pair D E X Y) (I:indexed D E) : indexed X Y.
Proof.
 split;[rewrite (source B),(destination B);apply I|].
 split;[exact (pair_aligned B (proj1 (proj2 I)))|].
 intros x y M. rewrite (source B),(destination B). apply (proj2 (proj2 I)).
 apply B;auto.
Qed.
Local Lemma pair_rename D E X Y (B:same_pair D E X Y) (I:renaming D E) : renaming X Y.
Proof.
 destruct I as [i [H K]]. exists i;split;[rewrite (source B),(destination B);auto|].
 intros x R. exact (proj1 (proj2 (pair_map B (root_iso D E H K)) _ R)).
Qed.
Local Lemma pair_products D E P Q X Y
 (B:same_pair P Q X Y) (I:plug D E P Q) : plug D E X Y.
Proof.
 destruct I as [C [G [H [W [V [eta T]]]]]].
 exists C,G,H,W,V,eta. constructor.
 - exact (ctx_ok T).
 - exact (first_ok T).
 - exact (second_ok T).
 - exact (paired T).
 - exact (eta_mate T).
 - exact (compat T).
 - rewrite (source B). exact (out1 T).
 - rewrite (destination B). exact (out2 T).
 - exact (pair_aligned B (residual T)).
 - intros x y M. exact (inherited T (proj2 (same_mates B x y) M)).
Qed.
Local Lemma pair_step rules D E X Y
 (B:same_pair D E X Y) (I:named_steps rules D E) : named_steps rules X Y.
Proof.
 apply separate_step_iff in I. apply separate_step_iff.
 destruct I as [J|[L [R [W [C [K [G [H [U [V [k [eta [p [q T]]]]]]]]]]]]]].
 - left;exact (pair_index B J).
 - right;exists L,R;split;auto. exists C,K,G,H,U,V,k,eta,p,q. constructor.
   + exact (contexts T).
   + exact (board_left T).
   + exact (board_right T).
   + exact (input_pair T).
   + exact (input_action T).
   + exact (compatible_boards T).
   + rewrite (source B). exact (product_left T).
   + rewrite (destination B). exact (product_right T).
   + exact (pair_aligned B (output_pair T)).
   + intros x y M. exact (residual_action T (proj2 (same_mates B x y) M)).
Qed.

(* At a composite, assign the middle names by transport from the
   new source. The old and new second maps then agree as well. *)
Local Lemma split_pair D M E X Y (B:same_pair D E X Y) (H:aligned D M) :
 exists Z,same_pair D M X Z /\ same_pair M E Z Y.
Proof.
 pose proof (proj1 (fibre_bijection D M) H) as F.
 assert (K:fibre_map X M (transport D M)).
 { rewrite (source B). exact (forget_names F). }
 set (Z:=carry X M K). exists Z.
 assert (T:same_pair D M X Z).
 { exact (@pair_by_map D M X Z _ (source B) eq_refl F (carry_map X M K)). }
 split;auto. constructor;[exact (destination T)|exact (destination B)|].
 intros u y;split;intro L.
 - destruct (proj2 H u (proj1 L)) as [x N].
   exact (mate_cat (mate_rev (proj1 (same_mates T _ _) N))
     (proj1 (same_mates B _ _) (mate_cat N L))).
 - destruct (proj2 (pair_aligned T H) u (proj1 L)) as [x N].
   exact (mate_cat (mate_rev (proj2 (same_mates T _ _) N))
     (proj2 (same_mates B _ _) (mate_cat N L))).
Qed.
Local Lemma base_align B : aligned_equations (named_basis B).
Proof. intros D E [eta [F _]]. exact (root_alignment F). Qed.
Local Lemma generated_pair B D E (G:generated (named_basis B) D E) :
 forall X Y,same_pair D E X Y -> generated (named_basis B) X Y.
Proof.
 induction G as [D E [eta [F A]]|D E I|D E N|D|D E J IH|D M E J IH T K|
                 D E P Q J IH T];intros X Y Z.
 - apply gen. exists eta. split;[exact (pair_map Z F)|].
   rewrite (source Z),(destination Z);exact A.
 - apply repr;exact (pair_index Z I).
 - apply rename;exact (pair_rename Z N).
 - apply repr;exact (pair_index Z (named_refl D)).
 - apply sym,IH,swap_pair;auto.
 - destruct (generated_exists (@base_align B) J) as [f H].
   destruct (split_pair Z (root_alignment (generated_map H))) as [U [W W']].
   eapply trans;[exact (IH _ _ W)|exact (K _ _ W')].
 - eapply context;[exact J|exact (pair_products Z T)].
Qed.
Local Lemma path_pair rules D E (L:path (named_steps rules) D E) :
 forall X Y,same_pair D E X Y -> path (named_steps rules) X Y.
Proof.
 induction L as [D|D M E J H IH];intros X Y Z.
 - apply one_step;left. exact (pair_index Z (named_refl D)).
 - destruct (step_backward J) as [f [F _]].
   destruct (split_pair Z (root_alignment F)) as [U [W W']].
   eapply go;[exact (pair_step W J)|exact (IH _ _ W')].
Qed.
Theorem reindex_generated B (D E X Y:named) f
 (A:graph_of X=graph_of D) (C:graph_of Y=graph_of E)
 (F:root_map D E f) (G:root_map X Y f) :
 mapped_generated (named_basis B) D E f <-> mapped_generated (named_basis B) X Y f.
Proof.
 rewrite !(generated_iff (@base_align B)).
 pose proof (@pair_by_map D E X Y f A C F G) as H.
 split;intros [K _];split;auto.
 - exact (generated_pair K H).
 - exact (generated_pair K (pair_rev H)).
Qed.
Theorem reindex_walk rules (D E X Y:named) f
 (A:graph_of X=graph_of D) (C:graph_of Y=graph_of E)
 (F:root_map D E f) (G:root_map X Y f) :
 walk rules D E f <-> walk rules X Y f.
Proof.
 rewrite !walk_iff. pose proof (@pair_by_map D E X Y f A C F G) as H.
 split;intros [K _];split;auto.
 - exact (path_pair K H).
 - exact (path_pair K (pair_rev H)).
Qed.
Local Lemma joins_pair rules D E X Y (Z:same_pair D E X Y)
 (L:named_joins rules D E) : named_joins rules X Y.
Proof.
 destruct L as [P [Q [I [J K]]]].
 destruct (path_map I) as [a A],(path_map J) as [b B].
 destruct (split_pair Z (root_alignment (proj2 (walk_path A)))) as [U [T S]].
 destruct (split_pair (swap_pair S) (root_alignment (proj2 (walk_path B)))) as [V [T' S']].
 exists U,V. split;[exact (path_pair I T)|]. split;[exact (path_pair J T')|].
 exact (pair_index (swap_pair S') K).
Qed.
Theorem reindex_join rules (D E X Y:named) f
 (A:graph_of X=graph_of D) (C:graph_of Y=graph_of E)
 (F:root_map D E f) (G:root_map X Y f) :
 map_join rules D E f <-> map_join rules X Y f.
Proof.
 rewrite <- (join_iff rules F),<- (join_iff rules G).
 pose proof (@pair_by_map D E X Y f A C F G) as H.
 split;[apply (joins_pair H)|apply (joins_pair (pair_rev H))].
Qed.

(* In particular the initial names on either graph and the proofs of
   bijectivity used when transporting the names are immaterial. *)
Theorem carry_independent B rules (D E X Y:named) f
 (A:graph_of X=graph_of D) (C:graph_of Y=graph_of E)
 (F:fibre_map D E f) (G:fibre_map X Y f) :
 (mapped_generated (named_basis B) D (carry D E F) f <->
  mapped_generated (named_basis B) X (carry X Y G) f) /\
 (walk rules D (carry D E F) f <-> walk rules X (carry X Y G) f) /\
 (map_join rules D (carry D E F) f <-> map_join rules X (carry X Y G) f).
Proof.
 pose proof (carry_map D E F) as H. pose proof (carry_map X Y G) as J.
 split;[exact (@reindex_generated B D (carry D E F) X (carry X Y G) f A C H J)|].
 split;[exact (@reindex_walk rules D (carry D E F) X (carry X Y G) f A C H J)|].
 exact (@reindex_join rules D (carry D E F) X (carry X Y G) f A C H J).
Qed.
