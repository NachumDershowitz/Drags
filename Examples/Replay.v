Require Import ColDecision ColExamples ColTests.
Eval vm_compute in
  outcome_of (decide_colimit cyclic_objects cyclic_maps).
Eval vm_compute in
  outcome_of (decide_colimit finite_objects finite_maps).
Print Assumptions ColTests.fresh_child.
