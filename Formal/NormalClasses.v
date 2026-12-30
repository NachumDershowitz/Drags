(* Section 7.4, last paragraph. Work on named drags, where names carry
   the chosen whole-fiber map. These definitions use real direct steps,
   including the inherited residual map in Indexed.extension. *)
Require Import ChurchRosser Indexed RootMaps ExplicitMaps Submission Sig89.
Require Import BalancedLift.
Set Implicit Arguments.

Definition representative_normal (r:Rel named) (N:named) :=
 forall Y, ~ direct r false N Y.
Definition class_normal (r:Rel named) (N:named) :=
 forall X, indexed N X -> representative_normal r X.

(* In fact a weaker condition suffices: every direct step available
   anywhere in the class stays in the class. *)
Definition closed_class (r:Rel named) (N:named) :=
 forall X Y, indexed N X -> direct r false X Y -> indexed N Y.

Lemma ordinary_or_sharing r X Y :
 named_steps r X Y <-> indexed X Y \/ direct r false X Y.
Proof.
 split.
 - intros [K|(L&R&P&Q&A&(C&G&H&w&v&eta&B)&U&V)];[now left|].
   right. exists L,R,P,Q,C,G,H,w,v,eta. repeat (split; [assumption|]).
   discriminate.
 - intros [K|(L&R&P&Q&C&G&H&w&v&eta&A&B&U&V&_)];[now left|].
   right. exists L,R,P,Q. split;auto. split;[|auto]. exists C,G,H,w,v,eta. exact B.
Qed.

Lemma class_normal_closed r N : class_normal r N -> closed_class r N.
Proof. intros A X Y I S. exfalso. exact (A X I Y S). Qed.

Lemma normal_is_invariant r N M : indexed N M ->
 (class_normal r N <-> class_normal r M).
Proof.
 intros I;split;intros H X J;apply H;
 eauto using named_sym,named_trans.
Qed.

Lemma path_in_class r N (A:closed_class r N) X Y :
 indexed N X -> path (named_steps r) X Y -> indexed N Y.
Proof.
 intros I H. induction H as [|U V W S P IH];[exact I|].
 apply IH. apply ordinary_or_sharing in S as [J|T].
 - exact (named_trans I J).
 - exact (A U V I T).
Qed.

Theorem closed_class_iff r N :
 closed_class r N <-> forall Y, path (named_steps r) N Y -> indexed N Y.
Proof.
 split.
 - intros H Y P. exact (path_in_class H (named_refl N) P).
 - intros H X Y I S. apply H. eapply go with X;[left;exact I|].
   apply one_step,ordinary_or_sharing. now right.
Qed.

(* No confluence needed for this direction. *)
Lemma comparison_join r D E P Q f a b :
 walk r D P a -> walk r E Q b ->
 mapped_sharing P Q (fun x=>b (f (inverse D a x))) -> map_join r D E f.
Proof. intros A B M. exists P,Q,a,b. auto. Qed.

Lemma joins_convert r D E :
 named_joins r D E -> convert (named_steps r) D E.
Proof.
 intros (P&Q&A&B&I).
 eapply chain;[apply paths_convert;exact A|].
 eapply go;[left;left;exact I|]. now apply conv_sym,paths_convert.
Qed.

Section Compare.
Variable ar : nat -> nat.
Variable R : assertions.
Hypothesis ranked_R : ranked ar R.
Hypothesis confl : fixed_confluence ar (instances R).

(* First move to the normal classes. Turn the resulting conversion
   into a common reduct inside the signature. *)
Lemma convert_closed (P Q:named) :
 Wiring.Good ar P ->
 closed_class (instances R) P -> closed_class (instances R) Q ->
 convert (named_steps (instances R)) P Q -> indexed P Q.
Proof.
 intros G A B C.
 pose proof (signature_instances (ranked_within ranked_R)) as K.
 assert (T:signature_confluence (fixed_signature ar) (instances R)).
 { intros D U V a b H. exact (@confl D U V a b (proj1 (fixed_within ar D) H)). }
 pose proof (proj1 (signature_conversion K C (proj2 (fixed_within ar P) G))) as V.
 destruct (proj1 (confluence_join (typed_confluence K T) P Q) V) as (F&H&J).
 exact (named_trans (proj1 (closed_class_iff _ _) A F (erase_path H))
       (named_sym (proj1 (closed_class_iff _ _) B F (erase_path J)))).
Qed.

Theorem compare_paths D E P Q f a b
 (F:root_map D E f) (G:Wiring.Good ar D)
 (A:walk (instances R) D P a) (B:walk (instances R) E Q b)
 (U:closed_class (instances R) P) (V:closed_class (instances R) Q) :
 map_join (instances R) D E f <->
 mapped_sharing P Q (fun x=>b (f (inverse D a x))).
Proof.
 split;[|exact (comparison_join f A B)].
 intros J.
 apply (proj1 (mapped_iff (joining_map F (proj2 (walk_path A)) (proj2 (walk_path B))))).
 apply convert_closed;auto.
 - apply fixed_within. exact (proj2 (signature_walk (signature_instances (ranked_within ranked_R))
       A (proj2 (fixed_within ar D) G))).
 - eapply chain;[apply conv_sym,paths_convert;exact (proj1 (walk_path A))|].
   eapply chain;[exact (joins_convert (proj2 (join_iff _ F) J))|].
   apply paths_convert. exact (proj1 (walk_path B)).
Qed.

Corollary unique_normal_class (D P Q:named) a b
 (G:Wiring.Good ar D)
 (A:walk (instances R) D P a) (B:walk (instances R) D Q b)
 (U:closed_class (instances R) P) (V:closed_class (instances R) Q) :
 mapped_sharing P Q (fun x=>b (inverse D a x)).
Proof.
 apply (proj1 (compare_paths (root_identity D) G A B U V)).
 apply (proj1 (join_iff _ (root_identity D))).
 exists D,D. split;[apply stay|]. split;[apply stay|apply named_refl].
Qed.
End Compare.
