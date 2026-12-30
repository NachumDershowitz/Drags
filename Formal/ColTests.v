(* Executable regression tests.  The first two spans fail at
   different stages.  The other two differ only in the demand
   for a cyclic or a finite value at an unconstrained vertex. *)
Require Import ColBase ColExamples ColCloseHorn ColCloseDiagram ColRigid ColFactor
               ColValuesClosure ColValues.
Set Implicit Arguments.

(* Sharing the computed table here is just a let-binding of the
   Horn closure, with exactly the same rigid comparison functions. *)
Definition stage_results A :=
 let facts:=ColCloseHorn.closure atom_eq (rigid_rules indices A legs) in
 let b:=fun u v=>has_fact atom_eq facts (EV u v) in
 let e:=fun p q=>has_fact atom_eq facts (EP p q) in
 if has_fact atom_eq facts conflict then None else
 let Q:=rigid_graph indices A b e in
 let g:=rigid_arms indices A b e in
 let R:=closed_pairs Q (requirements indices A g) in
 if consistent Q R then
    Some (Some (layer_test Q (ColValuesClosure.choose Q R) (length (verts Q))))
 else Some None.

Example clash_before_values : stage_results rigid_conflict=None.
Proof. vm_compute. reflexivity. Qed.
Example clash_after_values : stage_results value_conflict=Some None.
Proof. vm_compute. reflexivity. Qed.
Example cycle_detected : stage_results cyclic_span=Some (Some true).
Proof. vm_compute. reflexivity. Qed.
Example finite_detected : stage_results finite_span=Some (Some false).
Proof. vm_compute. reflexivity. Qed.


(* The actual certificate-producing solver, including its construction
   of the two positive witnesses. Record their vertex counts. *)
Require Import ColDecision.
Import ListNotations.
Inductive outcome := NoCocone | CoconeOnly (size:nat) | ColimitOfSize (size:nat).
Definition outcome_of {a J A ds} (verdict:Verdict a J A ds) : outcome :=
 match verdict with
 | Impossible _ => NoCocone
 | @OnlyCone _ _ _ _ H _ _ _ => CoconeOnly (length (verts H))
 | @Universal _ _ _ _ P _ _ => ColimitOfSize (length (verts P))
 end.

Example incompatible_operators :
 outcome_of (decide_colimit rigid_objects rigid_maps)=NoCocone.
Proof. vm_compute. reflexivity. Qed.
Example incompatible_values :
 outcome_of (decide_colimit value_objects value_maps)=NoCocone.
Proof. vm_compute. reflexivity. Qed.
Example forced_cycle :
 outcome_of (decide_colimit cyclic_objects cyclic_maps)=CoconeOnly 2.
Proof. vm_compute. reflexivity. Qed.
Example finite_colimit :
 outcome_of (decide_colimit finite_objects finite_maps)=ColimitOfSize 4.
Proof. vm_compute. reflexivity. Qed.

(* The second root of the right arm acquires its own constant child.
   Check the actual maps and edges, independently of vertex numbering. *)
Definition separate_children (P:graph) (f:family) :=
 let x:=cv (f 1) 0 in let y:=cv (f 2) 1 in
 let z:=cv (f 1) 1 in
 match args P x,args P y with
 | [u],[v]=>negb (x=?y) && (u=?z) && negb (u=?v) &&
     (roots P x =? 1) && (roots P y =? 1) &&
     match label P x,label P y,label P u,label P v with
     | inl 0,inl 0,inl 1,inl 1=>true
     | _,_,_,_=>false
     end
 | _,_=>false
 end.
Example fresh_child :
 match decide_colimit finite_objects finite_maps with
 | @Universal _ _ _ _ P f _ => separate_children P f
 | _=>false
 end=true.
Proof. vm_compute. reflexivity. Qed.

