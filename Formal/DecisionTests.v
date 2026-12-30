(* End-to-end checks, including all the hypotheses of Theorem 89. *)
From Coq Require Import List Arith.
Require Import Sharing ChurchRosser Indexed RootMaps ExplicitMaps Submission Sig89
 RankedSubmission DecideIndexed DecideIndexedTests NormalClasses NormalDecision AnyRootMap.
Require ClassWitness.
Set Implicit Arguments.

(* A genuine rule with an irreducible representative in a reducible
   class. The two arrows from the binary head can share their leaf. *)
Lemma representative_fails :
 let r:=instances ClassWitness.one_rule in
 representative_normal r ClassWitness.shared /\
 ~closed_class r ClassWitness.shared /\ ~class_normal r ClassWitness.shared.
Proof.
 intros r. destruct ClassWitness.normal_representative as [D [M [T N]]].
 assert (K:~closed_class r ClassWitness.shared).
 { intros U. exact (N (U _ _ M T)). }
 split;[exact D|]. split;[exact K|]. intro H. exact (K (class_normal_closed H)).
Qed.

Definition none : assertions := fun _ _ _=>False.
Lemma no_instances D E : ~instances none D E.
Proof. intro H. induction H;[destruct H as (eta&M&N);exact N|auto]. Qed.
Lemma every_class_normal D : class_normal (instances none) D.
Proof. intros X I Y (L&R&U&V&C&G&H&A&B&eta&J&_). exact (no_instances J). Qed.

Definition identity_nf ar : algorithm ar := fun D _=>D.
Arguments identity_nf ar : clear implicits.
Lemma computes_identity ar : computes_classes none (identity_nf ar).
Proof. intros D G. split;[apply stay|apply every_class_normal]. Qed.
Lemma trivial_rank ar : ranked ar none.
Proof. intros D E (eta&M&N);exact (False_rect _ N). Qed.
Lemma trivial_sound ar : ranked_sound ar none none.
Proof. intros D E H. contradiction (no_instances H). Qed.
Lemma trivial_test ar : ranked_test ar none none.
Proof. intros D E (eta&M&N). exact (False_rect _ N). Qed.
Lemma empty_confluent ar : fixed_confluence ar (instances none).
Proof.
 intros D P Q a b _ A B.
 destruct (walk_path A) as [J F],(walk_path B) as [K H].
 apply (proj1 (join_iff _ (root_compose (root_inverse F) H))).
 exists P,Q. split;[apply stay|]. split;[apply stay|].
 pose proof (proj1 (closed_class_iff _ D) (class_normal_closed (@every_class_normal D))) as T.
 exact (named_trans (named_sym (T P J)) (T Q K)).
Qed.

Definition nullary := fun _:nat=>0.
Lemma good_constants f m : Wiring.Good nullary (constants f m).
Proof.
 constructor;[apply (once (well _))|intros;reflexivity|apply (closed_args (well _))].
Qed.
Lemma identity_spec (D E:named) f (X:Wiring.Good nullary D) (Y:Wiring.Good nullary E) :
 try_map (identity_nf nullary) D E X Y f = true <-> congruent_by nullary none D E f.
Proof.
 exact (@try_map_spec nullary none none (@trivial_rank nullary) (@trivial_rank nullary)
    (@empty_confluent nullary) (@trivial_test nullary) (@trivial_sound nullary) _ (@computes_identity nullary) D E X Y f).
Qed.

Lemma swap_fails : ~congruent_by nullary none pair pair swap.
Proof.
 rewrite <- (@identity_spec pair pair swap (good_constants _ _) (good_constants _ _)).
 vm_compute. discriminate.
Qed.
Lemma identity_succeeds : congruent_by nullary none pair pair (fun x=>x).
Proof.
 rewrite <- (@identity_spec pair pair _ (good_constants _ _) (good_constants _ _)).
 vm_compute. reflexivity.
Qed.
Lemma search_succeeds :
 some_map (identity_nf nullary) pair pair (good_constants _ _) (good_constants _ _)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma search_wrong_roots :
 some_map (identity_nf nullary) pair (constants (fun x=>x) (fun _=>2))
 (good_constants _ _) (good_constants _ _)=false.
Proof. vm_compute. reflexivity. Qed.
Lemma empty_support :
 let X:=constants (fun x=>x) (fun _=>0) in
 some_map (identity_nf nullary) X X (good_constants _ _) (good_constants _ _)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma unrooted_difference :
 some_map (identity_nf nullary) (constants (fun x=>x) (fun _=>0))
 (constants (fun _=>0) (fun _=>0)) (good_constants _ _) (good_constants _ _)=false.
Proof. vm_compute. reflexivity. Qed.
