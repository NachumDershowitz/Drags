(* Name assignments on whole fibres, Section 7. *)
From Coq Require Import List Arith Lia Permutation.
Require Import Sharing Indexed.
Set Implicit Arguments.
Definition support D := filter (fun x=>0 <? roots D x) (verts D).
Lemma support_ok D x : In x (support D) <-> rooted D x.
Proof. unfold support,rooted,live;now rewrite filter_In,Nat.ltb_lt. Qed.
Definition seek (D:named) n :=
 match find (fun x=>Nat.eqb (name D x) n) (support D) with
 | Some v=>v | None=>0
 end.
Lemma lookup (D:named) x : rooted D x -> seek D (name D x)=x.
Proof.
 intro X. unfold seek. destruct (find _ _) eqn:H.
 - apply find_some in H. destruct H as [Y L]. apply support_ok in Y.
   apply Nat.eqb_eq in L. exact (distinct D Y X L).
 - pose proof (find_none _ _ H _ (proj2 (support_ok D x) X)) as E.
   change (Nat.eqb (name D x) (name D x)=false) in E. now rewrite Nat.eqb_refl in E.
Qed.
Definition transport (D E:named) x := seek E (name D x).
Lemma per_root D E (A:aligned D E) x : rooted D x -> mates D E x (transport D E x).
Proof.
 intro X. destruct (proj1 A x X) as [y M].
 unfold transport. rewrite (proj1 (proj2 (proj2 M))),(lookup _ (proj1 (proj2 M)));auto.
Qed.
Lemma nd_image (f:nat->nat) l : NoDup l ->
 (forall x y, In x l -> In y l -> f x=f y -> x=y) -> NoDup (map f l).
Proof.
 induction 1 as [|x l H D IH];simpl;intro F;constructor.
 - intro I. apply in_map_iff in I. destruct I as [y [Y K]].
   apply H. now rewrite (F x y (or_introl eq_refl) (or_intror K) (eq_sym Y)).
 - apply IH. intros;eapply F;auto.
Qed.
Definition root_map (D E:named) (f:nat->nat) :=
 Permutation (map f (support D)) (support E) /\
 forall x,rooted D x -> name D x=name E (f x) /\ roots D x=roots E (f x).
Theorem fibre_bijection D E : aligned D E <-> root_map D E (transport D E).
Proof.
 split.
 - intro A. split.
   + apply NoDup_Permutation.
     * apply nd_image;[apply NoDup_filter;apply (once (well D))|].
       intros x y X Y T. apply support_ok in X,Y.
       pose proof (proj1 (proj2 (proj2 (per_root A X)))).
       pose proof (proj1 (proj2 (proj2 (per_root A Y)))).
       apply (distinct D X Y);congruence.
     * apply NoDup_filter;apply (once (well E)).
     * intro y. rewrite in_map_iff,support_ok. split.
       -- intros [x [<- X]]. apply support_ok in X. exact (proj1 (proj2 (per_root A X))).
       -- intro Y. destruct (proj2 A _ Y) as [x M]. exists x.
          split;[eapply mate_unique;[apply per_root;[exact A|apply M]|exact M]|apply support_ok;apply M].
   + intros x X. exact (proj2 (proj2 (per_root A X))).
 - intros [P F]. assert (U:forall x,rooted D x -> mates D E x (transport D E x)).
   { intros x X;split;auto. split;auto. apply support_ok.
     eapply Permutation_in;[exact P|apply in_map;apply support_ok;auto]. }
   split;[eauto|]. intros y Y. apply support_ok in Y.
   pose proof (Permutation_in y (Permutation_sym P) Y) as J.
   apply in_map_iff in J. destruct J as [x [<- X]]. exists x;apply U,support_ok;auto.
Qed.
Lemma trim D (p:nat->bool) :
 mass D p=Wiring.vsum (support D) (fun x=>if p x then roots D x else 0).
Proof.
 unfold mass,weight,support. rewrite vsum_filter. apply Wiring.vsum_ext.
 intros x X. destruct (roots D x);simpl;destruct (p x);reflexivity.
Qed.
Theorem forget_index D E : indexed D E -> sharing D E.
Proof.
 intros [S [A B]]. split;auto. intros p q T. rewrite !trim.
 rewrite <- (vsum_perm _ (proj1 (proj1 (fibre_bijection D E) A))),vsum_map.
 apply Wiring.vsum_ext;intros x X. apply support_ok in X.
 pose proof (per_root A X) as M. rewrite (T _ _ (B _ _ M)),(proj2 (proj2 (proj2 M)));auto.
Qed.
