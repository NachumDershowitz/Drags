(* Lemma 87. Assemble the compatibility clauses and the residual map
   after staging on the shared context. All premises about the staged
   boards are explicit. *)
From Coq Require Import List Arith.
Require Import Sharing Indexed Interface.
Set Implicit Arguments.
Lemma surviving_in (L D:named) G C B (P:board_ok L C G B)
 (X:graph_of D=output G B) x : live L x -> B x=None ->
 live D x /\ label D x=label L x.
Proof.
 intros Y J. rewrite X. destruct (part_left (proj1 P) x Y) as [U V].
 split;[apply output_live;split;auto;now apply keep_iff|exact V].
Qed.
Section Stages.
Context {L R D E P Q:named} {C G G' K J J' F S T:graph}
 {B B' W W' U V:board} {eta mu r:nat->nat}.
Variable I : extension L R D E C G G' B B' eta.
Variable O : extension D E P Q K J J' W W' mu.
Hypothesis fresh : forall x,live K x -> ~live L x.
Hypothesis left_sum : beside L F S.
Hypothesis left_out : graph_of P=output S U.
Lemma composed_inheritance x y :
 mates P Q x y -> mates L R x y \/ (live F x /\ x=y).
Proof.
 intros M. assert (Live:live S x).
 { destruct M as [[X _] _]. rewrite left_out in X. now apply output_live in X as [X _]. }
 destruct (inherited O M) as [H|[K1 Y]].
 - destruct (inherited I H) as [A|[A Y]];auto. right;split;auto.
   destruct (part_cases left_sum _ Live) as [Z|Z];auto.
   exfalso. exact (separate (proj1 (first_ok I)) (proj1 (proj2 (first_ok I))) x Z A).
 - right;split;auto. destruct (part_cases left_sum _ Live) as [Z|Z];auto.
   contradiction (fresh _ K1 Z).
Qed.
(* An old binding is followed through H. A new one is present only
   where the old binding was undefined. *)
Hypothesis UL : forall x,live L x ->
 U x=option_map r (match B x with Some z=>Some z | None=>W x end).
Hypothesis VR : forall y,live R y ->
 V y=option_map r (match B' y with Some z=>Some z | None=>W' y end).
Hypothesis old : forall x y,bisim C C x y -> bisim F F (r x) (r y).
Hypothesis new : forall x y u v a,live D x -> live E y ->
 label D x=inr a -> label E y=inr a -> W x=Some u -> W' y=Some v ->
 bisim F F (r u) (r v).
Lemma final_binding x y a : live L x -> live R y ->
 label L x=inr a -> label R y=inr a -> extends_choice F (U x) (V y).
Proof.
 intros X Y A Z. rewrite (UL x X),(VR y Y).
 pose proof (proj1 (compat I) x y a X Y A Z) as M.
 destruct (B x) as [u|] eqn:H, (B' y) as [v|] eqn:H';simpl in M|-*;try contradiction.
 - now apply old.
 - destruct (@surviving_in L D G C B (first_ok I) (out1 I) x X H) as [XL L1].
   destruct (@surviving_in R E G' C B' (second_ok I) (out2 I) y Y H') as [YR R1].
   rewrite A in L1;rewrite Z in R1.
   pose proof (proj1 (compat O) x y a XL YR L1 R1) as N.
   destruct (W x) as [u|] eqn:T1,(W' y) as [v|] eqn:T2;simpl in N|-*;try contradiction;auto.
   eapply new;eauto.
Qed.
(* A surviving context origin attaches either by an old C-wire,
   or by a K-wire to the input. Other wires have been staged away. *)
Hypothesis orig : forall z, live F z ->
 (live C z /\ U z=B z /\ V z=B' z) \/
 (live K z /\ U z=W z /\ V z=W' z /\ forall x,W z=Some x -> live L x).
Lemma final_attachment z : live F z -> V z=option_map eta (U z).
Proof.
 intro Z. destruct (orig z Z) as [[A [H K1]]|[A [H [K1 X]]]].
 - rewrite H,K1. apply (proj2 (compat I));auto.
 - rewrite H,K1,(proj2 (compat O) z A).
   destruct (W z) as [x|] eqn:T1;auto.
   pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (first_ok O))))) z x A T1) as Y.
   destruct (inherited I (eta_mate O Y)) as [M|[M _]].
   + simpl;f_equal. eapply mate_unique;[exact M|apply (eta_mate I);apply M].
   + exfalso. eapply (separate (proj1 (first_ok I)) (proj1 (proj2 (first_ok I))) x);eauto.
Qed.
Theorem assemble_stages (g:graph_ok F)
 (A:board_ok L F S U) (A':board_ok R F T V)
 (T1:graph_of Q=output T V) : extension L R P Q F S T U V eta.
Proof.
 constructor;auto.
 - exact (paired I).
 - exact (eta_mate I).
 - split;[exact final_binding|exact final_attachment].
 - exact (residual O).
 - exact composed_inheritance.
Qed.
End Stages.
