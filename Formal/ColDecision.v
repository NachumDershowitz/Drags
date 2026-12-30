(* A certificate-producing decision on the supplied finite diagram.
   The output contains the actual graph and its cocone in both
   successful branches. No choices of quotients or witnesses are inputs. *)
Require Export ColUniversal ColClose ColRigid ColValues ColLayer ColPaths ColObstruction.
Set Implicit Arguments.

Inductive Verdict (ar:nat->nat) (J:list nat) (A:nat->graph) (ds:arrows) : Type :=
| Impossible : (~exists H f,cone ar J A (given ds) H f) -> Verdict ar J A ds
| OnlyCone : forall H f,cone ar J A (given ds) H f ->
   (~exists P t,weak ar J A (given ds) P t) -> Verdict ar J A ds
| Universal : forall P f,colim ar J A (given ds) P f -> Verdict ar J A ds.

Definition decide_colimit ar J A ds (O:okobjs ar J A) (W:okds J A ds) :
 Verdict ar J A ds.
Proof.
 destruct (solve_rigid O W) as [[b [e B]]|I];[|exact (@Impossible ar J A ds I)].
 pose proof (proj1 B) as C. pose proof (proj2 B) as F.
 destruct (build_quotient O W C) as [Q [g M]].
 destruct (solve_values (qo M) (req_live M)) as [[c S]|N].
 - destruct (cutoff_fast (qo M) S) as [Y|T].
   + exact (@OnlyCone ar J A ds _ _ (compact_cone C M S) (cycle_bars O C F M S Y)).
   + exact (@Universal ar J A ds _ _ (exp_colimit O C F M S
         (places_once c _ (proj1 (qo M))) (places_spec (qo M) S T))).
 - apply Impossible. intros [H [f Z]]. apply N.
   exists H,(@fact J A g f). exact (conj (proj1 Z) (conj (fact_arrow O F M Z) (fact_respects F M Z))).
Defined.
