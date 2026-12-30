(* Named rooted vertices implement root maps modulo permutations within
   each fibre. The name function off the rooted support is immaterial. *)
From Coq Require Import List Arith Lia Permutation.
Require Import Sharing ChurchRosser.
Import ListNotations.
Set Implicit Arguments.
Definition rooted G x := live G x /\ 0<roots G x.
Record named := Named {
 graph_of :> Wiring.Drag;
 name : nat->nat;
 well : graph_ok graph_of;
 distinct : forall x y, rooted graph_of x -> rooted graph_of y ->
    name x=name y -> x=y
}.
Definition mates (D E:named) x y :=
 rooted D x /\ rooted E y /\ name D x=name E y /\ roots D x=roots E y.
Definition aligned (D E:named) :=
 (forall x, rooted D x -> exists y, mates D E x y) /\
 (forall y, rooted E y -> exists x, mates D E x y).
Definition indexed (D E:named) :=
 equal_values D E /\ aligned D E /\
 forall x y,mates D E x y -> bisim D E x y.
Definition renaming (D E:named) :=
 exists f,equimorphism D E f /\ forall x, rooted D x -> name D x=name E (f x).
Lemma mate_unique D E x y z : mates D E x y -> mates D E x z -> y=z.
Proof.
 intros [_ [A [B _]]] [_ [C [F _]]]. apply (distinct E A C); congruence.
Qed.
Lemma mate_rev D E x y : mates D E x y -> mates E D y x.
Proof. unfold mates. intuition congruence. Qed.
Lemma mate_cat D E K x y z : mates D E x y -> mates E K y z -> mates D K x z.
Proof. unfold mates. intuition congruence. Qed.
Lemma named_refl D : indexed D D.
Proof.
 split; [exact (proj1 (sharing_refl (well D)))|].
 assert (H:forall x,rooted D x -> mates D D x x) by (unfold mates;auto).
 split;[split;intros;eauto|].
 intros x y M. rewrite <- (mate_unique (H x (proj1 M)) M).
 apply bisim_refl; [apply well|exact (proj1 (proj1 M))].
Qed.
Lemma named_sym D E : indexed D E -> indexed E D.
Proof.
 intros [[F B] [[U V] P]]. split.
 - split;intros;[destruct (B _ H)|destruct (F _ H)];eauto using bisim_sym.
 - split; [split;intros;[destruct (V _ H)|destruct (U _ H)];eauto using mate_rev|].
   intros;apply bisim_sym,P,mate_rev;auto.
Qed.
Lemma named_trans D E K : indexed D E -> indexed E K -> indexed D K.
Proof.
 intros [[F B] [[U V] P]] [[F' B'] [[U' V'] P']]. split.
 - split.
   + intros x X. destruct (F x X) as [y Y].
     destruct (F' _ (proj1 (proj2 (bisim_step Y)))) as [z Z].
     exists z;eauto using bisim_trans.
   + intros z Z. destruct (B' z Z) as [y Y].
     destruct (B _ (proj1 (bisim_step Y))) as [x X].
     exists x;eauto using bisim_trans.
 - split.
   + split.
     * intros x X. destruct (U x X) as [y Y].
       destruct (U' y (proj1 (proj2 Y))) as [z Z];eauto using mate_cat.
     * intros z Z. destruct (V' z Z) as [y Y].
       destruct (V y (proj1 Y)) as [x X];eauto using mate_cat.
   + intros x z M. destruct (U x (proj1 M)) as [y Y].
     destruct (U' y (proj1 (proj2 Y))) as [t T].
     rewrite (mate_unique M (mate_cat Y T)). eauto using bisim_trans.
Qed.
Lemma rename_index D E : renaming D E -> indexed D E.
Proof.
 intros [f [F N]].
 assert (M:forall x,rooted D x -> mates D E x (f x)).
 { intros x [X Y]. destruct (proj2 F x X) as [_ [Q _]].
   unfold mates,rooted;repeat split;auto;try lia.
   - exact (proj1 (proj2 (bisim_step (equimorphism_rel F (well D) x X)))).
   - apply N; split;auto. }
 split; [exact (proj1 (Prop13_equimorphism (well D) (ex_intro _ f F)))|].
 split.
 - split;[eauto|]. intros y [Y R].
   pose proof (Permutation_in _ (Permutation_sym (proj1 F)) Y) as I.
   apply in_map_iff in I. destruct I as [x [<- L]]. exists x;apply M.
   split;auto. rewrite (proj1 (proj2 (proj2 F x L)));auto.
 - intros x y W. rewrite (mate_unique W (M x (proj1 W))).
   exact (equimorphism_rel F (well D) x (proj1 (proj1 W))).
Qed.

Definition beside D C G := transported_sum D C G (fun x=>x).
Definition board_ok D C G (W:board) :=
 beside D C G /\ graph_ok G /\ Wiring.valid G W /\ coherent G W /\
 (forall x y, live D x -> W x=Some y -> live C y) /\
 (forall x y, live C x -> W x=Some y -> rooted D y).
Record extension (D E P Q:named) C G H W V eta : Prop := {
 ctx_ok : graph_ok C;
 first_ok : board_ok D C G W;
 second_ok : board_ok E C H V;
 paired : aligned D E;
 eta_mate : forall x,rooted D x -> mates D E x (eta x);
 compat : compatible_right D E C W V eta;
 out1 : graph_of P=output G W;
 out2 : graph_of Q=output H V;
 residual : aligned P Q;
 inherited : forall x y, mates P Q x y ->
   mates D E x y \/ (live C x /\ x=y)
}.
Definition plug (D E P Q:named) :=
 exists C G H W V eta, extension D E P Q C G H W V eta.
Lemma part_left D C G (s:beside D C G) x : live D x ->
 live G x /\ label G x=label D x.
Proof.
 intro X. split; [eapply Permutation_in;[exact (proj1 s)|apply in_or_app;auto]|].
 exact (eq_sym (proj1 (proj1 (proj2 s) _ X))).
Qed.
Lemma part_right D C G (s:beside D C G) x : live C x ->
 live G x /\ label G x=label C x.
Proof.
 intro X. split.
 - eapply Permutation_in;[exact (proj1 s)|apply in_or_app;right].
   rewrite map_id;auto.
 - exact (eq_sym (proj1 (proj2 (proj2 s) _ X))).
Qed.
Lemma part_cases D C G (s:beside D C G) x : live G x -> live D x \/ live C x.
Proof. intro X. destruct (copied_split s x X) as [L|[y [Y <-]]];auto. Qed.
Lemma lift_left D E C G H (d:graph_ok D) (e:graph_ok E)
 (s:beside D C G) (t:beside E C H) x y : bisim D E x y -> bisim G H x y.
Proof.
 intro B. destruct (bisim_step B) as [X [Y _]].
 eapply bisim_trans; [apply bisim_sym;exact (copied_left d s x X)|].
 eapply bisim_trans;[exact B|exact (copied_left e t y Y)].
Qed.
Lemma lift_ctx D E C G H (c:graph_ok C)
 (s:beside D C G) (t:beside E C H) x y : bisim C C x y -> bisim G H x y.
Proof.
 intro B. destruct (bisim_step B) as [X [Y _]].
 eapply bisim_trans; [apply bisim_sym;exact (copied_right c s x X)|].
 eapply bisim_trans;[exact B|exact (copied_right c t y Y)].
Qed.
Lemma parallel_values D E C G H (d:graph_ok D) (e:graph_ok E) (c:graph_ok C)
 (s:beside D C G) (t:beside E C H) (ev:equal_values D E) : equal_values G H.
Proof.
 split;intros x X.
 - destruct (part_cases s x X) as [A|B].
   + destruct (proj1 ev x A) as [y Y]. exists y. exact (lift_left d e s t Y).
   + exists x. exact (lift_ctx c s t (bisim_refl c x B)).
 - destruct (part_cases t x X) as [A|B].
   + destruct (proj2 ev x A) as [y Y]. exists y. exact (lift_left d e s t Y).
   + exists x. exact (lift_ctx c s t (bisim_refl c x B)).
Qed.
Section Projection.
Context {D E P Q:named} {C G H:graph} {W V:board} {eta:nat->nat}.
Variable ext : extension D E P Q C G H W V eta.
Variable sh : indexed D E.
Let s := proj1 (first_ok ext).
Let t := proj1 (second_ok ext).
Lemma same_bound : same_labels G H W V.
Proof.
 destruct (compat ext) as [F U].
 intros a. split; intros [x [X [L K]]].
 - destruct (part_cases s x X) as [A|B].
   + destruct (proj1 (proj1 sh) _ A) as [y Y].
     destruct (bisim_step Y) as [_ [M [T _]]].
     destruct (part_left s x A) as [_ R]. destruct (part_left t y M) as [I J].
     unfold keep,Wiring.keep in K. destruct (W x) eqn:W0;try discriminate.
     destruct (Wiring.typed (proj1 (proj1 (proj2 (proj2 (first_ok ext))))) x W0)
       as [_ [[k Z] _]]. change (label G x=inr k) in Z.
     specialize (F x y k A M ltac:(congruence) ltac:(congruence)).
     exists y. split;auto. split; [congruence|].
     rewrite W0 in F. unfold keep,Wiring.keep. destruct (V y);simpl in *; tauto.
   + exists x. destruct (part_right s x B) as [_ Z]. destruct (part_right t x B) as [I J].
     split;auto. split;[congruence|]. unfold keep,Wiring.keep in *.
     rewrite U;auto. destruct (W x);auto.
 - destruct (part_cases t x X) as [A|B].
   + destruct (proj2 (proj1 sh) _ A) as [y Y].
     destruct (bisim_step Y) as [M [_ [T _]]].
     destruct (part_left t x A) as [_ R]. destruct (part_left s y M) as [I J].
     unfold keep,Wiring.keep in K. destruct (V x) eqn:V0;try discriminate.
     destruct (Wiring.typed (proj1 (proj1 (proj2 (proj2 (second_ok ext))))) x V0)
       as [_ [[k Z] _]]. change (label H x=inr k) in Z.
     specialize (F y x k M A ltac:(congruence) ltac:(congruence)).
     exists y. split;auto. split; [congruence|].
     rewrite V0 in F. unfold keep,Wiring.keep. destruct (W y);simpl in *; tauto.
   + exists x. destruct (part_right t x B) as [_ Z]. destruct (part_right s x B) as [I J].
     split;auto. split;[congruence|]. unfold keep,Wiring.keep in *.
     rewrite U in K;auto. destruct (W x);auto.
Qed.
Lemma boards_match : matches G H W V.
Proof.
 intros x u X B. destruct (compat ext) as [F U].
 destruct (part_cases s x X) as [A|A].
 - destruct (proj1 (proj1 sh) _ A) as [y Y].
   destruct (bisim_step Y) as [_ [M [T _]]].
   destruct (part_left s x A) as [_ R]. destruct (part_left t y M) as [I J].
   destruct (Wiring.typed (proj1 (proj1 (proj2 (proj2 (first_ok ext))))) x B)
       as [_ [[k Z] _]]. change (label G x=inr k) in Z.
   specialize (F x y k A M ltac:(congruence) ltac:(congruence)).
   rewrite B in F. destruct (V y) as [v|] eqn:VY;[|contradiction].
   exists y,v. split;auto. split;[congruence|].
   split;auto. exact (lift_ctx (ctx_ok ext) s t F).
 - destruct (part_right s x A) as [_ R]. destruct (part_right t x A) as [I J].
   exists x,(eta u). split;auto. split;[congruence|].
   split;[now rewrite (U x A),B|].
   apply (lift_left (well D) (well E) s t). apply (proj2 (proj2 sh)).
   apply (eta_mate ext). exact (proj2 (proj2 (proj2 (proj2 (proj2 (first_ok ext))))) x u A B).
Qed.
Theorem indexed_extension : indexed P Q.
Proof.
 pose proof (first_ok ext) as F1. destruct F1 as [_ [O [J [K _]]]].
 pose proof (second_ok ext) as F2. destruct F2 as [_ [O' [J' [K' _]]]].
 pose proof (parallel_values (well D) (well E) (ctx_ok ext) s t (proj1 sh)) as Vals.
 destruct (Lemma49_values O O' J J' K K' same_bound Vals (or_intror boards_match)) as [A R].
 split; [rewrite (out1 ext),(out2 ext);exact R|].
 split; [exact (residual ext)|]. intros x y M.
 assert (B:bisim G H x y).
 { destruct (inherited ext M) as [U|[U ->]].
   - apply (lift_left (well D) (well E) s t). apply (proj2 (proj2 sh));auto.
   - apply (lift_ctx (ctx_ok ext) s t). exact (bisim_refl (ctx_ok ext) y U). }
 destruct M as [[X _] [[Y _] _]].
 rewrite (out1 ext) in X|-*. rewrite (out2 ext) in Y|-*.
 apply output_live in X,Y. specialize (A x y B).
 now rewrite (resolve_id G W x (proj2 X)),(resolve_id H V y (proj2 Y)) in A.
Qed.
End Projection.
Theorem sharing_products D E P Q : indexed D E -> plug D E P Q -> indexed P Q.
Proof.
 intros S [C [G [H [W [V [eta B]]]]]]. eapply indexed_extension;eauto.
Qed.
Definition generated := cong renaming indexed plug.
Definition named_steps := step renaming indexed plug.
Definition named_joins := joins renaming indexed plug.
Theorem soundness90 (eqns rules:Rel named) :
 (forall l r, rules l r -> generated eqns l r) ->
 forall u v, named_joins rules u v -> generated eqns u v.
Proof. exact (@lemma90 named renaming indexed plug eqns rules). Qed.
