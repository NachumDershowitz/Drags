(* Finite positive Horn closure. A round adds the head of the first
   enabled clause whose head is still missing. The number of clauses
   with missing heads strictly decreases, even with duplicate clauses. *)
From Coq Require Import List Arith Bool Lia.
Import ListNotations.
Set Implicit Arguments.

Section FiniteHorn.
Context {X:Type} (eqX:forall x y:X,{x=y}+{x<>y}).
Definition clause := (list X * X)%type.
Variable rules:list clause.

Definition models (P:X->Prop) :=
 forall c,In c rules -> (forall a,In a (fst c) -> P a) -> P (snd c).
Definition has_fact (xs:list X) x :=
 if in_dec eqX x xs then true else false.
Definition missing (xs:list X) (c:clause) := negb (has_fact xs (snd c)).
Definition ready (xs:list X) (c:clause) :=
 missing xs c && forallb (has_fact xs) (fst c).
Definition debt xs := length (filter (missing xs) rules).
Fixpoint run (fuel:nat) xs :=
 match fuel with
 | 0=>xs
 | S k=>match find (ready xs) rules with
        | None=>xs
        | Some c=>run k (snd c::xs)
        end
 end.
Definition closure := run (length rules) [].
Definition proves := has_fact closure.

Lemma has_fact_spec xs x : has_fact xs x=true <-> In x xs.
Proof. unfold has_fact. destruct (in_dec eqX x xs);intuition discriminate. Qed.

Lemma ready_spec xs c : ready xs c=true <->
 ~In (snd c) xs /\ (forall a,In a (fst c) -> In a xs).
Proof.
 unfold ready,missing. rewrite andb_true_iff,negb_true_iff,forallb_forall.
 split.
 - intros [N U]. split.
   + intro I. apply has_fact_spec in I. congruence.
   + intros a I;apply has_fact_spec,U,I.
 - intros [N U]. split.
   + destruct (has_fact xs (snd c)) eqn:E;auto.
     exfalso. apply N,has_fact_spec,E.
   + intros a I;apply has_fact_spec,U,I.
Qed.

Lemma decreasing (c:clause) xs rs :
 length (filter (missing (snd c::xs)) rs) <= length (filter (missing xs) rs).
Proof.
 induction rs as [|a rs IH];cbn [filter];[auto|].
 destruct (missing (snd c::xs) a) eqn:D,(missing xs a) eqn:F;
   cbn [length];try lia.
 unfold missing in D,F. apply negb_false_iff,has_fact_spec in F.
 rewrite (proj2 (has_fact_spec (snd c::xs) (snd a)) ltac:(now right)) in D. discriminate.
Qed.

Lemma strict_debt xs c (I:In c rules) (R:ready xs c=true) :
 debt (snd c::xs)<debt xs.
Proof.
 apply ready_spec in R as [N _]. unfold debt.
 induction rules as [|a rs IH];cbn [In filter] in *;[tauto|].
 destruct I as [E|T].
 - subst a. assert (A:missing (snd c::xs) c=false).
   { unfold missing. rewrite (proj2 (has_fact_spec (snd c::xs) (snd c)) ltac:(now left)). reflexivity. }
   assert (B:missing xs c=true).
   { unfold missing,has_fact. destruct (in_dec eqX (snd c) xs);intuition. }
   rewrite A,B. simpl. pose proof (decreasing c xs rs);lia.
 - specialize (IH T). destruct (missing (snd c::xs) a) eqn:D,(missing xs a) eqn:F;
     simpl;try lia.
   unfold missing in D,F. apply negb_false_iff,has_fact_spec in F.
   rewrite (proj2 (has_fact_spec (snd c::xs) (snd a)) ltac:(now right)) in D. discriminate.
Qed.

Lemma no_ready xs (E:find (ready xs) rules=None) : models (fun a=>In a xs).
Proof.
 intros c I D. destruct (in_dec eqX (snd c) xs);auto.
 pose proof (find_none _ _ E c I) as F.
 assert (ready xs c=true) by (apply ready_spec;auto). congruence.
Qed.

Lemma enough fuel xs (N:debt xs<=fuel) :
 models (fun a=>In a (run fuel xs)).
Proof.
 revert xs N. induction fuel as [|n IH];intros xs N.
 - intros c I D. cbn. destruct (in_dec eqX (snd c) xs);auto.
   assert (A:ready xs c=true) by (apply ready_spec;auto).
   pose proof (strict_debt xs c I A);lia.
 - cbn [run]. destruct (find _ _) as [c|] eqn:E;[|now apply no_ready].
   apply find_some in E as [I R]. apply IH.
   pose proof (strict_debt xs c I R);lia.
Qed.

Theorem closure_model : models (fun a=>proves a=true).
Proof.
 assert (H:debt []<=length rules) by (unfold debt;pose proof (filter_length (missing []) rules);lia).
 intros c I T. apply has_fact_spec. apply (enough [] H c I).
 intros a A;apply has_fact_spec,T,A.
Qed.

Lemma invariant (P:X->Prop) (M:models P) fuel xs (S:forall a,In a xs->P a) :
 forall a,In a (run fuel xs) -> P a.
Proof.
 revert xs S. induction fuel as [|n IH];intros xs S;cbn [run];auto.
 destruct (find _ _) as [c|] eqn:E;auto.
 apply find_some in E as [I R]. apply ready_spec in R as [_ B].
 apply IH. intros a [<-|T];auto.
Qed.

Theorem closure_least (P:X->Prop) (M:models P) a (T:proves a=true) : P a.
Proof.
 apply has_fact_spec in T. apply (invariant M (length rules) []);[intros x []|exact T].
Qed.
End FiniteHorn.
