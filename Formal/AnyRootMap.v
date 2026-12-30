(* The introduction does not supply a map. Enumerate the finitely many
   assignments on the source support, check them, and apply the fixed-map
   procedure. Values off the live rooted support need not be enumerated. *)
From Coq Require Import List Arith Permutation.
Require Import Sharing ChurchRosser Indexed RootMaps ExplicitMaps Submission
 Sig89 RankedSubmission NormalDecision.
Import ListNotations.
Set Implicit Arguments.

Fixpoint assignments (u v:list nat) : list (nat->nat) :=
 match u with
 | [] => [fun _=>0]
 | x::xs => flat_map (fun y=>
      map (fun g z=>if z =? x then y else g z) (assignments xs v)) v
 end.
Lemma assignments_complete u v f :
 (forall x, In x u -> In (f x) v) ->
 exists g, In g (assignments u v) /\ forall x, In x u -> g x=f x.
Proof.
 induction u as [|x u IH];intro H.
 - exists (fun _=>0). split;[now left|contradiction].
 - destruct (IH (fun z Z=>H z (or_intror Z))) as (g&G&A).
   exists (fun z=>if z =? x then f x else g z). split.
   + simpl. apply in_flat_map. exists (f x). split;[apply H;now left|].
     apply in_map_iff. exists g. auto.
   + intros z Z. destruct (Nat.eqb_spec z x) as [->|N];auto.
     apply A. destruct Z as [E|I];[congruence|exact I].
Qed.

Definition valid_map (D E:named) (f:nat->nat) :
 {fibre_map D E f}+{~fibre_map D E f}.
Proof.
 destruct (Nat.eq_dec (length (support E)) (length (map f (support D)))) as [N|N].
 2:{ right. intros [P _]. apply N. symmetry. now apply Permutation_length. }
 destruct (Forall_dec (fun y=>In y (map f (support D)))
    (fun y=>in_dec Nat.eq_dec y (map f (support D))) (support E)) as [K|K].
 2:{ right. intros [P _]. apply K,Forall_forall.
     intros x X. exact (Permutation_in x (Permutation_sym P) X). }
 destruct (Forall_dec (fun x=>roots D x=roots E (f x))
    (fun x=>Nat.eq_dec _ _) (support D)) as [H|H].
 - left. split.
   + apply Permutation_sym,NoDup_Permutation_bis.
     * apply NoDup_filter,(once (well E)).
     * rewrite N. apply Nat.le_refl.
     * rewrite Forall_forall in K. exact K.
   + intros x X. rewrite Forall_forall in H. apply H,support_ok;auto.
 - right. intros [_ A]. apply H,Forall_forall. intros x X. apply A,support_ok;auto.
Defined.

Definition congruent_by ar B (D E:named) (f:nat->nat) :=
 exists F:fibre_map D E f, ranked_generated ar B D (carry D E F) f.

(* Changing the function outside its support, or the proof that the map
   is admissible, cannot change the answer. No proof irrelevance used. *)
Lemma change_support ar B (D E:named) (f g:nat->nat)
 (F:fibre_map D E f) (G:fibre_map D E g)
 (K:forall x, rooted D x -> g x=f x) :
 ranked_generated ar B D (carry D E F) f ->
 ranked_generated ar B D (carry D E G) g.
Proof.
 intros (_&X&Y&T).
 pose proof (carry_map D E F) as M.
 pose proof (carry_map D E G) as N.
 split;[exact N|]. split;[exact X|]. split;[exact Y|].
 eapply ChurchRosser.trans;[exact T|]. apply ChurchRosser.repr.
 assert (H:within (fixed_signature ar) E) by (apply fixed_within; exact Y).
 split;[exact H|]. split;[exact H|]. apply rename_index.
 exists (fun y=>y). split.
 - split;[rewrite map_id;apply Permutation_refl|].
   intros y _. rewrite map_id. auto.
 - intros y Z. destruct (fibre_onto F (y:=y) Z) as (x&V&<-).
   change (name (carry D E F) (f x)=name (carry D E G) (f x)).
   rewrite <- (proj1 (proj2 M _ V)),<- (K x V).
   exact (proj1 (proj2 N _ V)).
Qed.

Definition try_map ar (nf:algorithm ar) (D E:named)
 (X:Wiring.Good ar D) (Y:Wiring.Good ar E) (f:nat->nat) :=
 match valid_map D E f with
 | left F => decide_at nf D E F X Y
 | right _ => false
 end.
Arguments try_map {ar} nf D E X Y f.
Definition some_map ar (nf:algorithm ar) (D E:named)
 (X:Wiring.Good ar D) (Y:Wiring.Good ar E) :=
 existsb (try_map nf D E X Y) (assignments (support D) (support E)).
Arguments some_map {ar} nf D E X Y.

Section Check.
Variable ar:nat->nat.
Variables B R:assertions.
Hypothesis equations:ranked ar B.
Hypothesis rules:ranked ar R.
Hypothesis confl:fixed_confluence ar (instances R).
Hypothesis tests:ranked_test ar B R.
Hypothesis sound:ranked_sound ar B R.
Variable nf:algorithm ar.
Hypothesis computes:computes_classes R nf.
Variables D E:named.
Hypothesis X:Wiring.Good ar D.
Hypothesis Y:Wiring.Good ar E.

Theorem try_map_spec f : try_map nf D E X Y f=true <-> congruent_by ar B D E f.
Proof.
 unfold try_map. destruct (valid_map D E f) as [F|N].
 - rewrite (@decide_at_spec ar B R equations rules confl tests sound nf computes D E f F X Y).
   split;[intro H;exists F;exact H|].
   intros (G&T). exact (@change_support ar B D E f f G F (fun _ _=>eq_refl) T).
 - split;[discriminate|]. intros (F&_). contradiction.
Qed.

Theorem some_map_spec :
 some_map nf D E X Y=true <-> exists f, congruent_by ar B D E f.
Proof.
 unfold some_map. rewrite existsb_exists. split.
 - intros (f&_&J). exists f. now apply try_map_spec.
 - intros (f&F&G).
   assert (H: forall x, In x (support D) -> In (f x) (support E)).
   { intros x K. apply support_ok. exact (fibre_at F (proj1 (support_ok D x) K)). }
   destruct (assignments_complete _ _ f H) as (g&L&A).
   exists g. split;[exact L|]. apply try_map_spec.
   assert (K:forall x, rooted D x -> g x=f x) by (intros;apply A,support_ok;auto).
   pose proof (forget_names (root_ext g (carry_map D E F) K)) as M.
   exists M. eapply change_support;[exact K|exact G].
Qed.
End Check.
