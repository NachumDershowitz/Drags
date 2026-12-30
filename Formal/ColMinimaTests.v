(* The same certified program on the empty diagram, a closed unary
   loop and the disjoint pair of that loop with an open vertex. *)
Require Import ColBase ColDecision ColExamples ColMinima.
Import ListNotations.
Set Implicit Arguments.

Lemma no_generators J A : okds J A [].
Proof. intros i j a D;contradiction. Qed.
Lemma empty_family ar A : okobjs ar [] A.
Proof. intros i I;contradiction. Qed.

Theorem empty_diagram ar A :
 match decide_colimit (empty_family ar A) (no_generators [] A) with
 | @Universal _ _ _ _ P _ _ => verts P=[] /\ rts P=[] /\ edges P=[]
 | _=>False
 end.
Proof. vm_compute. split;[reflexivity|split;reflexivity]. Qed.

Lemma one_loop : okobjs unary [0] (singleton circle).
Proof. intros i I;exact circle_good. Qed.

Definition has_loop P x :=
 (args P x=[x]) /\ label P x=inl 0 /\ roots P x=1.
Theorem closed_cycle :
 match decide_colimit one_loop (no_generators [0] (singleton circle)) with
 | @Universal _ _ _ _ P f _ =>
   length (verts P)=1 /\ has_loop P (cv (f 0) 0)
 | _=>False
 end.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition components (i:nat) := match i with 0=>circle | _=>source end.
Lemma components_valid : okobjs unary [0;1] components.
Proof. intros [|i] I;[exact circle_good|exact source_good]. Qed.

Theorem cycle_outside_open_cone :
 match decide_colimit components_valid (no_generators [0;1] components) with
 | @Universal _ _ _ _ P f _ =>
   let x:=cv (f 0) 0 in let y:=cv (f 1) 0 in
   length (verts P)=2 /\ has_loop P x /\ x<>y /\
   args P y=[] /\ roots P y=1 /\ (exists a,label P y=inr a)
 | _=>False
 end.
Proof. vm_compute;repeat split;try reflexivity;[discriminate|eexists;reflexivity]. Qed.
