(* Transport a finite address in the expanded graph to an arbitrary
   target satisfying the original pointwise equations. *)
Require Import ColBase ColAddr ColKids.
Import ListNotations.
Set Implicit Arguments.

Definition result (H:graph) (m:cmap) (a:addr) :=
 trace H (cv m (fst a)) (snd a).

Lemma matched_slot (F:nat->nat->Prop) xs ys (T:Forall2 F xs ys) i
 (I:i<length ys) : F (nth i xs 0) (nth i ys 0).
Proof.
 revert i I. induction T;intros [|i] I;cbn in *;auto;try lia.
 apply IHT;lia.
Qed.

Lemma nth_mapped (f:nat->nat) xs i (I:i<length xs) :
 nth i (map f xs) 0=f (nth i xs 0).
Proof.
 rewrite (nth_indep (map f xs) 0 (f 0));[apply map_nth|now rewrite length_map].
Qed.

Section Lift.
Context {ar Q E c H m}
 (O:object ar Q) (C:classes ar Q E c) (Z:object ar H)
 (M:arrow Q H m) (R:respects E H m).

Lemma lifted_slot t x i (L:live Q t) (B:bisim H H x (cv m t))
 (I:i<length (args Q t)) :
 live Q (nth i (map c (args Q t)) 0) /\
 bisim H H (nth i (args H x) 0) (cv m (nth i (map c (args Q t)) 0)).
Proof.
 pose proof (@edge_int Q (proj1 O) t i (conj L I)) as T.
 pose proof (closed_args (proj1 O) t _ L (nth_In (args Q t) 0 I)) as Y.
 rewrite (nth_mapped c _ I). split;[apply (c_live C);exact Y|].
 destruct (bisim_step B) as [_ [_ [_ U]]]. rewrite (proj2 (v_internal M T)) in U.
 pose proof (matched_slot U (i:=i) ltac:(now rewrite length_map)) as G.
 rewrite (nth_mapped (cv m) _ I) in G.
 eapply bisim_trans;[exact G|exact (c_force C Z M R _ Y)].
Qed.

Lemma result_pair a (N:node Q c a) :
 live Q (cls Q c a) /\ bisim H H (result H m a) (cv m (cls Q c a)).
Proof.
 induction N as [x X|x p i V [L B] U I].
 - split;[exact (c_live C x X)|exact (c_force C Z M R x X)].
 - exact (lifted_slot (cls Q c (x,p)) L B I).
Qed.

Theorem result_bisim a (N:node Q c a) :
 bisim H H (result H m a) (cv m (cls Q c a)).
Proof. exact (proj2 (result_pair N)). Qed.

Lemma result_live a (N:node Q c a) : live H (result H m a).
Proof. exact (proj1 (bisim_step (result_bisim N))). Qed.

Lemma result_shape a (N:node Q c a) (U:internal Q (cls Q c a)) :
 label H (result H m a)=label Q (cls Q c a) /\
 length (args H (result H m a))=length (args Q (cls Q c a)).
Proof.
 destruct (bisim_step (result_bisim N)) as [_ [_ [D F]]].
 destruct (v_internal M U) as [T W].
 split;[congruence|]. now rewrite (Forall2_length F),W,length_map.
Qed.

Lemma result_sons a (N:node Q c a) (U:internal Q (cls Q c a)) :
 args H (result H m a)=map (result H m) (sons Q c a).
Proof.
 unfold sons. rewrite map_map.
 change (args H (result H m a)=map (fun i=>nth i (args H (result H m a)) 0)
  (seq 0 (length (args Q (cls Q c a))))).
 rewrite <- (proj2 (result_shape N U)). symmetry. apply tablenat.
Qed.

Theorem result_op a (N:node Q c a) (U:internal Q (cls Q c a)) :
 label H (result H m a)=label Q (cls Q c a) /\
 args H (result H m a)=map (result H m) (kids Q c a).
Proof.
 split;[exact (proj1 (result_shape N U))|].
 destruct a as [x p]. unfold kids;cbn [snd fst].
 destruct p as [|j p],(label Q x) as [f|f] eqn:D;
   try exact (result_sons N U).
 assert (X:live Q x) by (inversion N;subst;auto).
 rewrite map_map. exact (proj2 (v_internal M (conj X (ex_intro _ f D)))).
Qed.
End Lift.
