(* Transfer the uniform input bindings unchanged. Reattach each active
   context origin at the mate of its target. *)
From Coq Require Import List Arith Bool Lia.
Require Import Wiring Sharing Sums Indexed Interface Product ContextStage FiniteStages
 Monotonicity RootMaps Protocol Balance BalancedCharges.
Require Inner.
Set Implicit Arguments.

Definition clean_board D K (W:board) :=
 (forall x y,live K x -> live K y -> dead W x -> label K x=label K y -> x=y) /\
 (forall x y,live K x -> live D y -> dead W x -> label K x<>label D y).
Definition proposal D (b:board) := forall a z,b a=Some z -> occurs D a.
Definition based K (b:board) := forall a z,b a=Some z -> live K z.
Lemma find_recipe D K G W (A:board_ok D K G W) (U:same_targets D W) :
 exists b:board,recipe D W b /\ based K b /\ proposal D b.
Proof.
 set (b:=fun a=>match find (Inner.accept D a) (verts D) with Some x=>W x|None=>None end).
 exists b. split.
 - intros x X. destruct (label D x) eqn:L.
   + apply (internal_stays (typed (proj1 (proj1 (proj2 (proj2 A)))))).
     exists n;change (label G x=inl n);rewrite (proj2 (part_left (proj1 A) x X));auto.
   + unfold b. destruct (find _ _) as [y|] eqn:Y.
     * apply find_some in Y as [Y T]. apply Inner.accept_eq in T.
       exact (held A U _ _ X Y ltac:(congruence)).
     * pose proof (find_none _ _ Y _ X) as N. apply Inner.accept_eq in L;congruence.
 - split;intros a z Z;unfold b in Z;destruct (find _ _) as [y|] eqn:Y;try discriminate;
     apply find_some in Y as [Y T].
   + exact (proj1 (proj2 (proj2 (proj2 (proj2 A)))) y z Y Z).
   + exists y;split;auto;apply Inner.accept_eq;auto.
Qed.
Lemma recipe_pair D E W V b (U:recipe D W b) (T:recipe E V b) : uniform_pair D E W V.
Proof.
 apply uniform_held. split;[|split];intros x y X Y M.
 - rewrite (U _ X),(U _ Y),M;auto.
 - rewrite (T _ X),(T _ Y),M;auto.
 - rewrite (U _ X),(T _ Y),M;auto.
Qed.
Lemma fixed_targets J W (A:graph_ok J) (V:valid J W) (U:uniform_on J W) : coherent J W.
Proof.
 split.
 - intros x y X Y M. unfold keep,Wiring.keep;rewrite (U _ _ X Y M);auto.
 - intros x y X Y M J0 J1. apply Wiring.keep_iff in J0 as [z Z].
   pose proof (U _ _ X Y M) as H. unfold resolve.
   rewrite (@rho_step J W x z (proj1 V) Z),(@rho_step J W y z (proj1 V) ltac:(rewrite <- H;exact Z)).
   apply (bisim_refl (output_ok A V)).
   apply rho_in;[apply V|exact (proj2 (proj2 (typed (proj1 V) _ Z)))].
Qed.

Definition reset (E K:graph) (b W:board) (mu:nat->nat) : board :=
 fun y=>if in_dec Nat.eq_dec y (verts E) then
    match label E y with inl _=>None|inr a=>b a end
 else if in_dec Nat.eq_dec y (verts K) then option_map mu (W y) else None.

Section Transfer.
Context {D E:named} {K G H:graph} {b W:board}.
Variable T:face D E.
Variable Z:forall a,toll D a=toll E a.
Variable C:graph_ok K.
Variable P:board_ok D K G W.
Variable R:beside E K H.
Variable O:graph_ok H.
Variable A:recipe D W b.
Variable I:based K b.
Variable J:proposal D b.
Variable N:clean_board D K W.
Let mu:=RootMaps.transport D E.
Let V:=reset E K b W mu.
Let S:=proj1 P.
Let g:=proj1 (proj2 P).
Let v:=proj1 (proj2 (proj2 P)).
Let t:=typed (proj1 v).
Let a:=proj1 (proj2 (proj2 (proj2 (proj2 P)))).
Let r:=proj2 (proj2 (proj2 (proj2 (proj2 P)))).
Let m:=per_root (proj1 T).
Lemma reset_recipe : recipe E V b.
Proof. intros x X;unfold V,reset. destruct in_dec;auto;contradiction. Qed.
Lemma reset_context x (X:live K x) : V x=option_map mu (W x).
Proof.
 unfold V,reset. destruct in_dec as [Y|Y];[contradiction (separate R O x Y X)|].
 destruct in_dec;auto;contradiction.
Qed.
Lemma match_input x y (M:mates D E x y) : W x=V y.
Proof.
 destruct (proj2 (proj2 (proj2 T))) as [] || idtac.
 rewrite (A _ (proj1 (proj1 M))),(reset_recipe _ (proj1 (proj1 (proj2 M)))).
 pose proof (proj2 (proj2 (proj2 T)) _ _ M) as H0.
 destruct (label D x) as [c|c];[destruct (label E y) as [d|d];auto;specialize (H0 d);intuition discriminate|].
 rewrite (proj1 (H0 c) eq_refl);auto.
Qed.
Lemma reset_dead x (X:live K x) : dead V x -> dead W x.
Proof.
 intros [z L]. rewrite (reset_context _ X) in L. destruct (W x) eqn:Y;[exists n;auto|discriminate].
Qed.
Lemma reset_clean : clean_board E K V.
Proof.
 split;intros x y X Y B L;pose proof (reset_dead X B) as B0.
 - exact (proj1 N _ _ X Y B0 L).
 - destruct B0 as [u U]. destruct (t U) as [_ [[d Q] _]].
   change (label G x=inr d) in Q. rewrite (proj2 (part_right S x X)) in Q.
   assert (R0:occurs E d) by (exists y;split;congruence). destruct (proj2 (proj1 (proj2 T) d) R0) as [w [W0 Y0]].
   exact (proj2 N _ _ X W0 (ex_intro _ u U) ltac:(congruence)).
Qed.
Lemma input_choice x y (X:live E x) (F:V x=Some y) : sprout E x /\ live K y.
Proof.
 rewrite (reset_recipe _ X) in F. destruct (label E x) as [w|w] eqn:M;[discriminate|].
 split;[exists w;auto|exact (I F)].
Qed.
Lemma context_choice x y (X:live K x) (F:V x=Some y) : sprout K x /\ rooted E y.
Proof.
 rewrite (reset_context _ X) in F. destruct (W x) eqn:M;[|discriminate].
 destruct (t M) as [_ [[w Q] _]]. split.
 - exists w;change (label K x=inr w). rewrite <- (proj2 (part_right S _ X));auto.
 - injection F as <-. exact (proj1 (proj2 (m (r X M)))).
Qed.
Lemma typed_reset : legal H V.
Proof.
 intros x y F. assert (L:live E x \/ live K x).
 { unfold V,reset in F;destruct in_dec;[left;auto|destruct in_dec;[right;auto|discriminate]]. }
 destruct L as [X|X].
 - destruct (input_choice _ X F) as [[u M] Y].
   split;[apply (whole_left R _ X)|]. split;[exists u|apply (whole_right R _ Y)].
   change (label H x=inr u). rewrite (proj2 (part_left R x X));auto.
 - destruct (context_choice _ X F) as [[u M] Y].
   split;[apply (whole_right R _ X)|]. split;[exists u|apply (whole_left R _ (proj1 Y))].
   change (label H x=inr u). rewrite (proj2 (part_right R x X));auto.
Qed.
Lemma follows_reset : follows (pin D E K) W V.
Proof.
 intros x y [H0|[X <-]].
 - rewrite <- (match_input H0). destruct (W x) eqn:V0;auto.
   right;split;[exact (a (proj1 (proj1 H0)) V0)|auto].
 - rewrite (reset_context _ X). destruct (W x) eqn:V0;auto. left;exact (m (r X V0)).
 exact Logic.I.
Qed.
Lemma lands_reset : lands (fun y x=>pin D E K x y) V.
Proof.
 intros x y F. destruct (part_cases R _ (proj1 (typed_reset x F))) as [X|X].
 - exists y;right;split;auto;exact (proj2 (input_choice _ X F)).
 - destruct (proj2 (proj1 T) _ (proj2 (context_choice _ X F))) as [z M]. exists z;left;auto.
Qed.
Lemma pin_unique : unique_on (pin D E K).
Proof. apply pin_function;exact (separate S g). Qed.
Lemma pin_back : unique_on (fun y x=>pin D E K x y).
Proof.
 intros y x z Q1 Q2. exact (@pin_function E D K (separate R O) y x z (pin_rev Q1) (pin_rev Q2)).
Qed.
Lemma chain_reset : chain_ok H V.
Proof.
 split;[exact typed_reset|].
 exact (new_acyclic (follows_rev follows_reset) pin_back lands_reset (Wiring.free (proj1 v))).
Qed.
Lemma charge_reset x y (M:pin D E K x y) :
 load G W x=load H V y /\ roots G x=roots H y.
Proof.
 split.
 - exact (@measured G H W V K D E b x y pin_unique pin_back follows_reset
        (proj1 v) chain_reset S R A reset_recipe I Z C M).
 - destruct M as [[X [Y [_ E0]]]|[X <-]].
   + rewrite <- (proj2 (proj2 (proj2 (whole_left S _ (proj1 X))))),
       <- (proj2 (proj2 (proj2 (whole_left R _ (proj1 Y)))));auto.
   + rewrite <- (proj2 (proj2 (proj2 (whole_right S _ X)))),
       <- (proj2 (proj2 (proj2 (whole_right R _ X))));auto.
Qed.
Lemma valid_reset : valid H V.
Proof.
 split;[exact chain_reset|]. intro y.
 assert (dec:forall x y:option nat,{x=y}+{x<>y}) by (decide equality;apply Nat.eq_dec).
 destruct (in_dec dec (Some y) (map V (verts H))) as [Y|Y].
 - apply in_map_iff in Y as [x [F _]]. destruct (lands_reset x F) as [z M].
   destruct (charge_reset M) as [M1 M2]. change (load H V y<=roots H y).
   rewrite <- M1,<- M2;apply v.
 - rewrite (@outside_charge H V y chain_reset);[lia|]. intros x Q. apply Y,in_map_iff.
   exists x;split;[auto|exact (proj1 (typed_reset x Q))].
Qed.
Lemma common_label x y (X:live E x) (Y:live K y) (L:label E x=label K y) :
 V x=V y.
Proof.
 assert (Y0:V y=None).
 { destruct (V y) eqn:Y0;auto. exfalso;exact (proj2 reset_clean _ _ Y X (ex_intro _ n Y0) (eq_sym L)). }
 rewrite Y0. destruct (V x) eqn:X0;auto.
 destruct (input_choice _ X X0) as [[u F] _]. change (label E x=inr u) in F.
 rewrite (reset_recipe _ X),F in X0. destruct (J X0) as [z [H0 L0]].
 pose proof (A z H0) as B0. rewrite L0,X0 in B0.
 rewrite (reset_context _ Y) in Y0.
 pose proof (proj1 (proj1 (proj2 (proj2 (proj2 P))))) as B1.
 destruct (part_left S _ H0) as [Z1 Q1],(part_right S _ Y) as [Z2 Q2].
 specialize (B1 z y Z1 Z2 ltac:(congruence)). unfold keep,Wiring.keep in B1.
 rewrite B0 in B1. destruct (W y);discriminate.
Qed.
Lemma uniform_reset : uniform_on H V.
Proof.
 intros x y X Y E0. destruct (part_cases R _ X) as [X0|X0],(part_cases R _ Y) as [Y0|Y0].
 - rewrite (proj2 (part_left R _ X0)),(proj2 (part_left R _ Y0)) in E0.
   rewrite (reset_recipe _ X0),(reset_recipe _ Y0),E0;auto.
 - rewrite (proj2 (part_left R _ X0)),(proj2 (part_right R _ Y0)) in E0.
   exact (common_label _ _ X0 Y0 E0).
 - rewrite (proj2 (part_right R _ X0)),(proj2 (part_left R _ Y0)) in E0.
   exact (eq_sym (common_label _ _ Y0 X0 (eq_sym E0))).
 - rewrite (proj2 (part_right R _ X0)),(proj2 (part_right R _ Y0)) in E0.
   destruct (V x) eqn:X1.
   + pose proof (proj1 reset_clean _ _ X0 Y0 (ex_intro _ n X1) E0);congruence.
   + destruct (V y) eqn:Y1;auto. pose proof (proj1 reset_clean _ _ Y0 X0 (ex_intro _ n Y1) (eq_sym E0));congruence.
Qed.
Lemma board_reset : board_ok E K H V.
Proof.
 split;auto. split;auto. split;[exact valid_reset|].
 split;[exact (fixed_targets O valid_reset uniform_reset)|]. split;intros x y X Y.
 - exact (proj2 (input_choice _ X Y)).
 - exact (proj2 (context_choice _ X Y)).
Qed.
Lemma ready_reset : compatible_right D E K W V mu.
Proof.
 split;[|exact reset_context]. intros x y u X Y H1 H2.
 rewrite (A _ X),(reset_recipe _ Y),H1,H2. destruct (b u) eqn:M;[|exact Logic.I].
 apply bisim_refl;[exact C|exact (I M)].
Qed.
End Transfer.
