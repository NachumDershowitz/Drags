(* Concrete consequences. Signature codes 0, 1 and 2 have the
   corresponding arities. Child positions in the formalization start at 0. *)
From Coq Require Import List Arith.
Require Import Terms MaxCopies StockBridge StockModel SectionEight.
Import TermDrag ListNotations.
Definition ar : nat->nat := fun x=>x.
Definition a := op 0 empty.
Definition f x := op 1 (join x empty).
Definition g x y := op 2 (join x (join y empty)).
Definition x := spr 0.
Definition y := spr 1.
Definition singleton (l r:tree) : rules := fun p q=>p=l /\ q=r.
Lemma example_step l r K theta :
  good_rule l r -> ranked ar l -> ranked ar r -> ranked ar (fill K (inst theta l)) ->
  constructed ar (singleton l r) (position K) (fill K (inst theta l)) (fill K (inst theta r)).
Proof.
 intros A B C D. apply Theorem93;auto.
 - intros p q [-> ->]. auto.
 - exists l,r,K,theta;repeat split.
Qed.
Ltac case_proof l r K u :=
 exact (example_step l r K u ltac:(unfold good_rule; simpl;intuition congruence)
   ltac:(repeat split) ltac:(repeat split) ltac:(repeat split)).
Lemma duplicate :
 constructed ar (singleton (f x) (g x x)) [] (f a) (g a a).
Proof. case_proof (f x) (g x x) root (fun _:nat=>a). Qed.
Lemma contract :
 constructed ar (singleton (g x x) (f x)) [] (g a a) (f a).
Proof. case_proof (g x x) (f x) root (fun _:nat=>a). Qed.
Lemma erase :
 constructed ar (singleton (f x) a) [] (f (f a)) a.
Proof. case_proof (f x) a root (fun _:nat=>f a). Qed.
Lemma collapse_root :
 constructed ar (singleton (f x) x) [] (f y) y.
Proof. case_proof (f x) x root (fun _:nat=>y). Qed.
Lemma collapse_inside :
 constructed ar (singleton (f x) x) [1] (g a (f x)) (g a x).
Proof. case_proof (f x) x (down 2 (join a empty) root empty) (fun _:nat=>x). Qed.
Lemma equal_values :
 constructed ar (singleton (g x y) (g x x)) [] (g a a) (g a a).
Proof. case_proof (g x y) (g x x) root (fun _:nat=>a). Qed.
Lemma two_different_tags :
 count_occ Nat.eq_dec (stock_labels (g x y) (g x x)) 0=2 /\
 count_occ Nat.eq_dec (stock_labels (g x y) (g x x)) 1=1.
Proof. split;reflexivity. Qed.

(* An inconsistent assignment to the two occurrences cannot be read
   from any such board, independently of which extra copies are supplied. *)
Lemma impossible_duplicate :
 ~read_at (singleton (f x) (g x x)) [] (f a) (g a (f a)).
Proof.
 intro B.
 assert (W:system ar (singleton (f x) (g x x))).
 { intros p q [-> ->]. split;[unfold good_rule;simpl;intuition congruence|repeat split]. }
 destruct (@Lemma94 ar _ _ _ _ W B) as (l&r&K&theta&[-> ->]&At&Left&Right).
 destruct K;[|discriminate]. unfold g,x,f,a in Right. simpl in Right. injection Right. congruence.
Qed.
