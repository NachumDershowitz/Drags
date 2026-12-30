(* Reconciliation of the two sums with the original framed pair. *)
From Coq Require Import List Arith Bool.
Require Import Sharing Indexed ChurchRosser Interface Frames Draw Layout Tests
 Protocol BoundNames Reattach Lift CutPlan Comparisons Projection RestoreSound.
Import ListNotations.
Set Implicit Arguments.
Definition outer_vars f l := flat_map (fun y=>
 match mark f (level l y) (origin l y) with inl _=>[]|inr a=>[a] end) (replicas l).
Lemma passive_out f l p D t m d U (M:exact_mask D t p U m)
 (K:forall c a,~In (p c a) (outer_vars f l)) : passive (restore f l m d).
Proof.
 intros y a Y H. simpl in *. destruct (m a) eqn:J;auto.
 destruct (proj1 (M _) J) as [c [v [_ [_ E]]]].
 exfalso;apply (K c v). unfold outer_vars. apply in_flat_map.
 exists y;split;auto. rewrite H. now left.
Qed.
Lemma enclose rules X Y P Q : indexed X P -> indexed Y Q ->
 convert (named_steps rules) P Q -> convert (named_steps rules) X Y.
Proof.
 intros I J K. eapply chain;[apply one_step;left;left;exact I|].
 eapply chain;[exact K|apply one_step;right;left;exact J].
Qed.
Theorem reunite rules f q l D E X Y t p m d A Z W
 (R:variants rules) (F:face D E) (B:drawn f D X) (C:drawn f E Y)
 (L:allocation f q l) (T:specifies f q l t) (N:private D E p)
 (J:forall c a,d (p c a)=(c,a)) (K:forall c a,~In (p c a) (outer_vars f l))
 (M:exact_mask D t p (universe (sample t)) m) (H:copies D E t p A)
 (G:forms A (side false (universe (sample t))) Z)
 (I:forms A (side true (universe (sample t))) W)
 (V:travel rules m Z W) : convert (named_steps rules) X Y.
Proof.
 pose proof (fun c h=>proj1 (H c h)) as D1.
 pose proof (fun c h=>proj2 (H c h)) as E1.
 destruct N as [N [N' _]].
 destruct (@restore_sound f q l D D t p m d A false Z (plan_sound B) L T
     (face_self D) N J M D1 G) as [S [Budget Bind]].
 destruct (@restore_sound f q l D E t p m d A true W (plan_sound C) L T
     F N' J M E1 I) as [S' _].
 destruct (plan_drawn S) as [P O],(plan_drawn S') as [Q O'].
 pose proof (@project f q l D D X t p m d false A Z P L T (face_self D) N J M D1 G B O) as P1.
 pose proof (@project f q l D E Y t p m d true A W Q L T F N' J M E1 I C O') as P2.
 apply (enclose (named_sym P1) (named_sym P2)).
 apply (@lift_travel rules (restore f l m d) (replicas l) Z W P Q R eq_refl
    (conj (reps_unique L) (fun _=>iff_refl _)) Bind (@passive_out f l p D t m d _ M K)
    Budget O O' V).
Qed.
