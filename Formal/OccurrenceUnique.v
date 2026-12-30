(* Theorem 84.  The two right extensions can have different
   equimorphic copies of the left context.  The routing is indexed by
   context sprouts and may distinguish two wires with the same left
   target.  No function on left vertices is assumed. *)
From Coq Require Import List Arith Permutation.
Require Import Sharing OccurrencePairing OccurrenceProduct.
Set Implicit Arguments.

Definition binding_copy L R C D (B W:board) i :=
  equimorphism C D i /\
  (forall s x a, live L s -> live R x -> label L s = inr a ->
    label R x = inr a -> match B s, W x with
      | None,None => True
      | Some t,Some v => live C t /\ bisim D D (i t) v
      | _,_ => False
    end).
Definition compatible_copy_occ L R C D (B W:board) i xs ys :=
  binding_copy L R C D B W i /\
  forall z,live C z -> match_targets xs ys (B z) (W (i z)).
Definition fixed_route C (W:board) i (route:board) :=
  forall z,live C z -> W (i z)=route z.
Definition functional_values R xs ys :=
  forall x y z, paired_at xs ys x y -> paired_at xs ys x z -> bisim R R y z.

Lemma binding_match L R C D E G H i j B W U
 (c:graph_ok C) (S:disjoint_sum R D G) (T:disjoint_sum R E H)
 (d:graph_ok D) (e:graph_ok E)
 (p:binding_copy L R C D B W i) (q:binding_copy L R C E B U j)
 (nv:no_new_variables L R) (w:Wiring.valid G W)
 x v (X:live R x) (Y:W x=Some v) :
 exists t, U x=Some t /\ bisim G H v t.
Proof.
 destruct (Wiring.typed (proj1 w) x Y) as (_ & [a A] & _).
 assert (K:label R x = inr a).
 { rewrite (proj1 (proj1 (proj2 S) x X)). exact A. }
 destruct (nv x a X K) as (s & M & F).
 pose proof (proj2 p s x a M X F K) as Z.
 pose proof (proj2 q s x a M X F K) as Z'.
 rewrite Y in Z. destruct (B s) as [z|]; [|contradiction].
 destruct (U x) as [t|]; [|contradiction].
 destruct Z as [I b],Z' as [_ b'].
 exists t. split;auto.
 pose proof (bisim_step b) as [Z1 [Z2 _]].
 pose proof (bisim_step b') as [J1 [J2 _]].
 eapply bisim_trans; [exact (bisim_sym (copied_right d S v Z2))|].
 eapply bisim_trans; [exact (bisim_sym b)|].
 eapply bisim_trans; [exact (bisim_sym (equimorphism_rel (proj1 p) c z I))|].
 eapply bisim_trans; [exact (equimorphism_rel (proj1 q) c z I)|].
 eapply bisim_trans; [exact b'|].
 exact (copied_right e T t J2).
Qed.

Lemma routed_matches L R C D E G H i j B W U
 (r:graph_ok R) (c:graph_ok C) (S:disjoint_sum R D G) (T:disjoint_sum R E H)
 (d:graph_ok D) (e:graph_ok E)
 (p:binding_copy L R C D B W i) (q:binding_copy L R C E B U j)
 (nv:no_new_variables L R) (w:Wiring.valid G W)
 (F:forall z,live C z -> extends_choice R (W (i z)) (U (j z))) :
 matches G H W U.
Proof.
 pose proof (reindex_sum S (proj1 p)) as S'.
 pose proof (reindex_sum T (proj1 q)) as T'.
 intros x v X A. destruct (copied_split S' x X) as [I|(z & Z & <-)].
 - destruct (binding_match c S T d e p q nv w x I A) as [t [L1 V1]].
   destruct (bisim_step (shared_left r S' T' x I)) as [_ [M [N _]]].
   exists x,t;auto.
 - destruct (bisim_step (shared_right c S' T' z Z)) as [_ [M [N _]]].
   specialize (F z Z). rewrite A in F.
   destruct (U (j z)) as [t|] eqn:J;[|contradiction].
   change (bisim R R v t) in F.
   destruct (bisim_step F) as [P [Q _]].
   exists (j z),t. split;auto. split;auto. split;auto.
   exact (bisim_trans (bisim_sym (copied_left r S' v P))
       (bisim_trans F (copied_left r T' t Q))).
Qed.

Theorem unique_by_values a L R C D E G H i j B W U
 (r:graph_ok R) (c:graph_ok C) (d:graph_ok D) (e:graph_ok E)
 (g:Wiring.Good a G) (h:Wiring.Good a H)
 (S:disjoint_sum R D G) (T:disjoint_sum R E H)
 (nv:no_new_variables L R)
 (p:binding_copy L R C D B W i) (q:binding_copy L R C E B U j)
 (w:Wiring.valid G W) (u:Wiring.valid H U)
 (F:coherent G W) (K:coherent H U)
 (A:forall z,live C z -> extends_choice R (W (i z)) (U (j z))) :
 sharing (output G W) (output H U).
Proof.
 assert (A':forall z,live C z -> extends_choice R (U (j z)) (W (i z))).
 { intros z Z. specialize (A z Z). destruct (W (i z)),(U (j z));
   try exact A;apply bisim_sym;auto. }
 pose proof (routed_matches r c S T d e p q nv w A) as M.
 pose proof (routed_matches r c T S e d q p nv u A') as N.
 assert (l:same_labels G H W U).
 { intros a'. split; eauto using sends_bound. }
 pose proof (wf_from_signature g) as g'.
 pose proof (wf_from_signature h) as h'.
 pose proof (reindex_sum S (proj1 p)) as S'.
 pose proof (reindex_sum T (proj1 q)) as T'.
 apply (Lemma49_sharing g h w u F K l (sharing_transport r c S' T') (or_intror M)).
 apply (charge_transport r c g' h' S' T').
 - apply matching_lift;auto.
 - intros x X. destruct (bisim_step (shared_left r S' T' x X)) as (L' & Y & Z & _).
   apply (keep_agrees (proj1 F) (proj1 K) l x x L' Y Z).
 - intros x X. destruct (bisim_step (shared_right c S' T' x X)) as (L' & Y & Z & _).
   apply (keep_agrees (proj1 F) (proj1 K) l (i x) (j x) L' Y Z).
Qed.

Theorem theorem84_occurrences a L R C D E G H i j xs ys B W U route
 (r:graph_ok R) (c:graph_ok C) (d:graph_ok D) (e:graph_ok E)
 (g:Wiring.Good a G) (h:Wiring.Good a H)
 (S:disjoint_sum R D G) (T:disjoint_sum R E H)
 (nv:no_new_variables L R) (pair:pairing L R xs ys)
 (p:compatible_copy_occ L R C D B W i xs ys)
 (q:compatible_copy_occ L R C E B U j xs ys)
 (rw:fixed_route C W i route) (ru:fixed_route C U j route)
 (w:Wiring.valid G W) (u:Wiring.valid H U)
 (F:coherent G W) (K:coherent H U) :
 sharing (output G W) (output H U).
Proof.
 apply (unique_by_values r c d e g h S T nv (proj1 p) (proj1 q) w u F K).
 intros z Z. pose proof (proj2 p z Z) as A.
 rewrite (rw z Z) in A|-*. rewrite (ru z Z).
 destruct (route z) as [y|];[|exact I].
 destruct (B z) as [x|];[|contradiction].
 apply bisim_refl;auto.
 exact (paired_live (proj1 (proj2 pair)) (paired_reverse A)).
Qed.

(* If every split goes to a single pointed class, the routing is
   unnecessary for uniqueness of the output up to sharing. *)
Theorem theorem84_bisimilar_splits a L R C D E G H i j xs ys B W U
 (r:graph_ok R) (c:graph_ok C) (d:graph_ok D) (e:graph_ok E)
 (g:Wiring.Good a G) (h:Wiring.Good a H)
 (S:disjoint_sum R D G) (T:disjoint_sum R E H)
 (nv:no_new_variables L R) (ft:functional_values R xs ys)
 (p:compatible_copy_occ L R C D B W i xs ys)
 (q:compatible_copy_occ L R C E B U j xs ys)
 (w:Wiring.valid G W) (u:Wiring.valid H U)
 (F:coherent G W) (K:coherent H U) :
 sharing (output G W) (output H U).
Proof.
 apply (unique_by_values r c d e g h S T nv (proj1 p) (proj1 q) w u F K).
 intros z Z. pose proof (proj2 p z Z) as A. pose proof (proj2 q z Z) as A'.
 destruct (B z) as [x|],(W (i z)) as [v|],(U (j z)) as [t|];
   try contradiction;[exact (ft x v t A A')|exact I].
Qed.
