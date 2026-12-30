(* Joint addresses for Lemma 91. The first side chooses a wire
   chain. Induction runs backward along that chain alone. In a
   multiply charged block we can force any one named occurrence. *)
From Coq Require Import List Arith Lia Bool.
Require Import Wiring Sharing Product Indexed Interface Frames FiniteStages
 OccurrencePairing OccurrencePresent OccurrenceTrace BlockLoads BlockStage BlockWitness Joint.
Set Implicit Arguments.

Lemma last_attachment B x v (A:reaches B x v) :
 exists z,ge B x z /\ B z=Some v.
Proof.
 induction A as [x v X|x y v X R IH].
 - exists x. split;[left|];auto.
 - destruct IH as [z [M N]]. exists z. split;[right;eapply step_ge;eauto|auto].
Qed.
Lemma transport_landing G W ns t x y
 (B:bisim (output G W) (output G W) (resolve G W x) (resolve G W y)) :
 landing G W ns (fun z=>z) t y -> landing G W ns (fun z=>z) t x.
Proof.
 intros [u [A P]]. exists u;split;auto. exact (bisim_trans B P).
Qed.
Section JointAddresses.
Context {L R C G H:graph} {B V:board} {a:pairs}.
Variable O:operation L R C G H B V a.
Variable F:occurrence_face L R (map fst a) (map snd a).
Let I:=left_board O.
Let J:=right_board O.
Let b:=proj1 (proj1 (proj2 (proj2 I))).
Let vld:=proj1 (proj1 (proj2 (proj2 J))).
Let outG:=output_ok (proj1 (proj2 I)) (proj1 (proj2 (proj2 I))).
Let outH:=output_ok (proj1 (proj2 J)) (proj1 (proj2 (proj2 J))).
Let coh:=proj1 (proj2 (proj2 (proj2 I))).
Let coh':=proj1 (proj2 (proj2 (proj2 J))).
Definition companions x y :=
 (live C x /\ x=y) \/
 (live L x /\ live R y /\ forall l,label L x=inr l <-> label R y=inr l).
Definition works x t :=
 target a C B V t /\
 landing G B (map fst a) (fun x=>x) t x /\
 forall y,companions x y -> landing H V (map snd a) (fun x=>x) t y.
Lemma mates_here x y (M:0<mult a x y) : companions x y.
Proof.
 destruct (@locations _ _ _ (pos O) x y M) as [X Y].
 right;split;auto. split;auto.
 apply (proj2 (proj2 (proj2 F))).
 apply (proj2 (count_occ_In pair_eq _ _)) in M.
 apply In_nth_error in M as [n J1]. exists n. rewrite !nth_error_map,J1;auto.
Qed.
Lemma companions_keep x y (M:companions x y) (X:keep B x=true) : keep V y=true.
Proof.
 apply Sharing.keep_iff in X. apply Sharing.keep_iff.
 destruct M as [[M <-]|[M [N A]]];[apply (same_domain O x M X)|].
 destruct (V y) as [u|] eqn:Y;auto.
 destruct (proj1 (proj2 (typed vld y Y))) as [t L1].
 change (label H y=inr t) in L1.
 rewrite <- (proj1 (proj2 (whole_left (proj1 J) _ N))) in L1.
 pose proof (proj1 (coordinated O x y M N
               (eq_trans (proj2 (A t) L1) (eq_sym L1))) X).
 congruence.
Qed.
Lemma only_context z y (Z:live C z) (M:companions z y) : z=y.
Proof.
 destruct M as [[_ A]|[X _]];auto. contradiction (never_pattern z I X Z).
Qed.
Lemma enter_context z t (Z:live C z) (T:ctx_ok_at a C G H B V z t) :
 works z t.
Proof.
 destruct T as [A [X Y]]. split;auto. split;auto.
 intros y M. rewrite <- (only_context Z M);auto.
Qed.
Lemma free_context z (Z:live C z) (N:B z=None) : works z (inr z).
Proof.
 pose proof (proj2 (Sharing.keep_iff _ _) N) as K.
 pose proof (companions_keep (x:=z) (y:=z) (or_introl (conj Z eq_refl)) K) as K'.
 apply enter_context;auto. split;[simpl;auto|]. split.
 - exists z. split;[reflexivity|]. rewrite (resolve_id _ _ _ K).
   apply (bisim_refl outG),output_live. split;auto. apply (whole_right (proj1 I) _ Z).
 - exists z. split;[reflexivity|]. rewrite (resolve_id _ _ _ K').
   apply (bisim_refl outH),output_live. split;auto. apply (whole_right (proj1 J) _ Z).
Qed.
Lemma source_in_context z v w n (A:B z=Some v) (N:nth_error a n=Some (v,w)) :
 live C z.
Proof.
 assert (M:0<mult a v w).
 { apply (proj1 (count_occ_In pair_eq _ _));eapply nth_error_In;eauto. }
 destruct (@locations _ _ _ (pos O) v w M) as [X Y].
 destruct (part_cases (proj1 I) z (proj1 (typed b z A))) as [T|T];auto.
 contradiction (never_pattern v I X (proj1 (proj2 (proj2 (proj2 (proj2 I)))) _ _ T A)).
Qed.
Lemma final_attachment z v w n (A:B z=Some v) (A':V z=Some w)
 (N:nth_error a n=Some (v,w)) (K:keep B v=true) :
 works z (inl n).
Proof.
 assert (M:0<mult a v w).
 { apply (proj1 (count_occ_In pair_eq _ _));eapply nth_error_In;eauto. }
 pose proof (companions_keep (mates_here v w M) K) as K'.
 destruct (@locations _ _ _ (pos O) v w M) as [X Y].
 apply enter_context;[exact (@source_in_context z v w n A N)|].
 split;[simpl;exists v,w;auto|]. split.
 - exists v. split;[simpl;rewrite nth_error_map,N;auto|].
   unfold resolve. rewrite (rho_step z b A),(Wiring.unchanged G B v (proj1 (Sharing.keep_iff _ _) K)).
   apply (bisim_refl outG),output_live. split;auto. apply (whole_left (proj1 I) _ X).
 - exists w. split;[simpl;rewrite nth_error_map,N;auto|].
   unfold resolve. rewrite (rho_step z vld A'),(Wiring.unchanged H V w (proj1 (Sharing.keep_iff _ _) K')).
   apply (bisim_refl outH),output_live. split;auto. apply (whole_left (proj1 J) _ Y).
Qed.

Lemma backwards x z t (E:B x=Some z) (U:works z t) : works x t.
Proof.
 destruct U as [T [L1 R1]]. split;auto. split.
 - unfold landing,resolve. rewrite (rho_step x b E). exact L1.
 - intros y [[X <-]|[X [Y A]]].
   + pose proof (routing O x X) as M. rewrite E in M.
     destruct (V x) as [v|] eqn:R0;[|contradiction].
     unfold landing,resolve. rewrite (rho_step x vld R0).
     exact (R1 _ (mates_here z v M)).
   + pose proof (proj1 (proj2 (proj2 (proj2 (proj2 I)))) x z X E) as Z.
     destruct (proj1 (proj2 (typed b x E))) as [l K].
     change (label G x=inr l) in K. rewrite <- (proj1 (proj2 (whole_left (proj1 I) _ X))) in K.
     pose proof (choices O x y X Y K (proj1 (A l) K)) as M.
     rewrite E in M. destruct (V y) as [v|] eqn:R0;[|contradiction].
     eapply transport_landing;[|exact (R1 z (or_introl (conj Z eq_refl)))].
     unfold resolve. rewrite (rho_step y vld R0).
     apply (Lemma47_coherent coh').
     apply (component_bisim (intact_core (whole_right (proj1 J)))),bisim_sym. exact M.
Qed.
Lemma trace_backwards x z t (M:ge B x z) (U:works z t) : works x t.
Proof.
 destruct M as [->|P];auto. induction P; eauto using backwards.
Qed.
Lemma force x n (M:through B V x n a) : works x (inl n).
Proof.
 destruct M as [z [v [w [A [D [E [N K]]]]]]].
 exact (trace_backwards A (@final_attachment z v w n D E N K)).
Qed.
Lemma address_exists x (X:live G x) (Y:live C x \/ keep B x=false) :
 exists t, works x t.
Proof.
 pose proof (terminal x b) as End.
 pose proof (surviving x b X) as Z.
 destruct (part_cases (proj1 I) _ Z) as [P|P].
 - assert (Q:reaches B x (rho G B x)).
   { destruct (resolves G B x) as [J1|J1];auto. rewrite <- J1 in P,End.
     destruct Y as [A|A];[contradiction (never_pattern x I P A)|].
     apply Wiring.keep_iff in A as [t N]. congruence. }
   destruct (last_attachment Q) as [z [M T]].
   assert (Z1:live C z).
   { destruct (part_cases (proj1 I) _ (proj1 (typed b z T))) as [R0|R0];auto.
     contradiction (never_pattern _ I P (proj1 (proj2 (proj2 (proj2 (proj2 I)))) _ _ R0 T)). }
   pose proof (routing O z Z1) as F1. rewrite T in F1.
   destruct (V z) as [w|] eqn:A;[|contradiction].
   apply (proj2 (count_occ_In pair_eq _ _)) in F1.
   apply In_nth_error in F1 as [n N]. exists (inl n). apply force.
   exists z,(rho G B x),w. repeat split;auto. now apply Sharing.keep_iff.
 - exists (inr (rho G B x)). eapply trace_backwards;[apply resolves|].
   apply free_context;auto.
Qed.
Lemma context_result z t (Z:live C z) (U:works z t) : ctx_ok_at a C G H B V z t.
Proof.
 destruct U as [T [L1 R1]]. split;auto. split;auto. exact (R1 z (or_introl (conj Z eq_refl))).
Qed.
Theorem ctx_any z : live C z -> exists t,ctx_ok_at a C G H B V z t.
Proof.
 intro Z. destruct (address_exists z (proj1 (whole_right (proj1 I) _ Z)) (or_introl Z))
 as [t T]. exists t;apply context_result;auto.
Qed.
Theorem ctx_force z n : live C z -> through B V z n a -> ctx_ok_at a C G H B V z (inl n).
Proof. intros Z N. apply context_result;auto. now apply force. Qed.

Lemma variable_result x l t (X:live L x) (K:label L x=inr l)
 (N:keep B x=false) (U:works x t) : input_ok_at L R a C G H B V l t.
Proof.
 destruct U as [T [P Q]]. split;auto. split.
 - intros y Y M. destruct (whole_left (proj1 I) _ X) as [X1 [XL _]],
                          (whole_left (proj1 I) _ Y) as [Y1 [YL _]].
   assert (L1:label G y=label G x) by congruence.
   eapply transport_landing;[|exact P]. apply (proj2 coh);auto.
   rewrite (proj1 coh y x Y1 X1 L1);auto.
 - intros y Y M. apply Q. right. split;auto. split;auto. intro u. now rewrite M,K.
Qed.
Theorem var_any l : Joint.bound L B l -> exists t,input_ok_at L R a C G H B V l t.
Proof.
 intros [x [X [L1 N]]].
 destruct (address_exists x (proj1 (whole_left (proj1 I) _ X)) (or_intror N)) as [t T].
 exists t. exact (variable_result X L1 N T).
Qed.
Theorem var_force x l n : live L x -> label L x=inr l -> keep B x=false ->
 through B V x n a -> input_ok_at L R a C G H B V l (inl n).
Proof.
 intros X L1 N T. exact (variable_result X L1 N (force T)).
Qed.
End JointAddresses.
