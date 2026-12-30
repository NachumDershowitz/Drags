(* Indexed sharing for two contexts with the same vertices, labels and
   exits but possibly different initial root multiplicities. *)
From Coq Require Import List Arith Bool Permutation.
Require Import Sharing Indexed.
Set Implicit Arguments.

Definition same_body C K :=
 (forall x,live C x <-> live K x) /\
 (forall x,live C x -> label C x=label K x /\ args C x=args K x).
Lemma body_bisim C K (T:same_body C K) (O:graph_ok C) x (X:live C x) :
 bisim C K x x.
Proof.
 exists (fun u v=>live C u /\ u=v). split;[|auto].
 intros u v [U <-]. destruct (proj2 T u U) as [L A].
 split;auto. split;[apply (proj1 T);auto|]. split;auto.
 rewrite <-A. assert (Y:Forall2 (fun i j=>live C i /\ i=j) (args C u)
       (map (fun i=>i) (args C u))).
 { apply pair_projection. intros i I. split;[exact (closed_args O _ _ U I)|auto]. }
 now rewrite map_id in Y.
Qed.
Section Valences.
Context {D E P Q:named} {C K G H:graph} {W V:board} {eta:nat->nat}.
Hypotheses (A:indexed D E) (T:same_body C K) (O:graph_ok C) (Z:graph_ok K)
 (L:board_ok D C G W) (R:board_ok E K H V)
 (M:forall x,rooted D x -> mates D E x (eta x))
 (B:compatible_right D E C W V eta).
Let s:=proj1 L.
Let t:=proj1 R.
Lemma left_bisim x y (J:bisim D E x y) : bisim G H x y.
Proof.
 destruct (bisim_step J) as [X [Y _]].
 exact (bisim_trans (bisim_sym (copied_left (well D) s _ X))
        (bisim_trans J (copied_left (well E) t _ Y))).
Qed.
Lemma right_bisim x y (J:bisim C C x y) : bisim G H x y.
Proof.
 destruct (bisim_step J) as [X [Y _]].
 exact (bisim_trans (bisim_sym (copied_right O s _ X))
        (bisim_trans J (bisim_trans (body_bisim T O _ Y)
           (copied_right Z t _ (proj1 (proj1 T _) Y))))).
Qed.
Lemma track x y : mates D E x y \/ (live C x /\ x=y) -> bisim G H x y.
Proof.
 intros [U|[U <-]].
 - apply left_bisim;exact (proj2 (proj2 A) x y U).
 - apply right_bisim;exact (bisim_refl O _ U).
Qed.
Lemma body_values : equal_values G H.
Proof.
 split;intros x X.
 - destruct (part_cases s x X) as [I|I].
   + destruct (proj1 (proj1 A) x I) as [y Y]. exists y;apply left_bisim;auto.
   + exists x;apply track;auto.
 - destruct (part_cases t x X) as [I|I].
   + destruct (proj2 (proj1 A) x I) as [y Y]. exists y;apply left_bisim;auto.
   + exists x;apply track;right;split;[apply (proj1 T)|];auto.
Qed.
Lemma binds x y a (X:live D x) (Y:live E y)
 (F:label D x=inr a) (I:label E y=inr a) :
 match W x,V y with
 | None,None=>True
 | Some u,Some v=>bisim G H u v
 | _,_=>False end.
Proof.
 pose proof (proj1 B x y a X Y F I) as U.
 destruct (W x),(V y);try exact U;apply right_bisim;auto.
Qed.
Lemma context_data x (X:live C x) :
 live G x /\ live H x /\ label G x=label H x.
Proof.
 destruct (part_right s x X) as [U I],(part_right t x (proj1 (proj1 T _) X)) as [J F].
 destruct (proj2 T x X). split;auto. split;congruence.
Qed.
Lemma input_data x y (I:bisim D E x y) :
 live G x /\ live H y /\ label G x=label H y /\
 forall a,label G x=inr a ->
 match W x,V y with
 | None,None=>True
 | Some u,Some v=>bisim G H u v
 | _,_=>False end.
Proof.
 destruct (bisim_step I) as [X [Y [U _]]].
 destruct (part_left s _ X),(part_left t _ Y).
 split;auto. split;auto. split;[congruence|].
 intros a E1. apply (@binds x y a X Y);congruence.
Qed.
Lemma forwards : matches G H W V.
Proof.
 intros x u X J. destruct (part_cases s x X) as [I|I].
 - destruct (proj1 (proj1 A) x I) as [y Y].
   destruct (input_data Y) as [_ [F [N P1]]].
   destruct (Wiring.typed (proj1 (proj1 (proj2 (proj2 L)))) x J) as [_ [[k U] _]].
   specialize (P1 k U). rewrite J in P1.
   destruct (V y) as [v|] eqn:H1;[|contradiction]. exists y,v;auto.
 - destruct (context_data x I) as [_ [F N]]. exists x,(eta u). split;auto.
   split;auto. split;[now rewrite (proj2 B _ I),J|].
   apply track;left;apply M. exact (proj2 (proj2 (proj2 (proj2 (proj2 L)))) x u I J).
Qed.
Lemma backwards : matches H G V W.
Proof.
 intros y v Y J. destruct (part_cases t y Y) as [I|I].
 - destruct (proj2 (proj1 A) y I) as [x X].
   destruct (input_data X) as [F [_ [N P1]]].
   destruct (Wiring.typed (proj1 (proj1 (proj2 (proj2 R)))) y J) as [_ [[k U] _]].
   specialize (P1 k (eq_trans N U)). rewrite J in P1.
   destruct (W x) as [u|] eqn:H1;[|contradiction]. exists x,u. split;auto. split;auto.
   split;auto. now apply bisim_sym.
 - apply (proj1 T) in I. destruct (context_data y I) as [F [_ N]].
   rewrite (proj2 B _ I) in J. destruct (W y) as [u|] eqn:K1;inversion J;subst.
   exists y,u. split;auto. split;auto. split;auto.
   apply bisim_sym,track;left;apply M. exact (proj2 (proj2 (proj2 (proj2 (proj2 L)))) y u I K1).
Qed.
Theorem unequal_context_valences
 (X:graph_of P=output G W) (Y:graph_of Q=output H V)
 (N:aligned P Q)
 (I:forall x y,mates P Q x y -> mates D E x y \/ (live C x /\ x=y)) :
 indexed P Q.
Proof.
 assert (S:same_labels G H W V).
 { intro a;split;[apply (sends_bound forwards)|apply (sends_bound backwards)]. }
 destruct (proj2 L) as [OG [J [F _]]],(proj2 R) as [OH [U [F' _]]].
 destruct (Lemma49_values OG OH J U F F' S body_values (or_intror forwards)) as [K1 K2].
 split;[rewrite X,Y;exact K2|]. split;auto.
 intros x y M1. pose proof (K1 x y (track (I _ _ M1))) as K3.
 destruct M1 as [[x1 _] [[y1 _] _]]. rewrite X in x1|-*. rewrite Y in y1|-*.
 apply output_live in x1,y1.
 now rewrite (resolve_id G W x (proj2 x1)),(resolve_id H V y (proj2 y1)) in K3.
Qed.
End Valences.
