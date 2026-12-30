(* Decision of the first, rigid closure of a finite drag diagram.
   No choice of numerical bounds on the target of a cocone is needed. *)
Require Import ColBase ColCloseHorn ColCloseDiagram.
Import ListNotations.
Set Implicit Arguments.

Section FiniteRigid.
Variables (J:list nat) (A:nat->graph) (ds:arrows).
Local Notation B:=(closed_v J A ds).
Local Notation E:=(closed_p J A ds).
Local Notation R:=(rigid_rules J A ds).

Lemma read_closed a (N:clash J A ds=false) :
 read_fact B E a <-> proves atom_eq R a=true.
Proof.
 destruct a;[reflexivity|reflexivity|].
 change (False <-> clash J A ds=true);rewrite N;intuition discriminate.
Qed.

Theorem success_closed (N:clash J A ds=false) : rigid_closed J A ds B E.
Proof.
 apply rigid_rules_spec. intros c I D. apply (read_closed _ N).
 apply (closure_model atom_eq R c I). intros a Y.
 apply (read_closed a N),D,Y.
Qed.

Theorem rigid_minimal b e (U:rigid_closed J A ds b e) :
 clash J A ds=false /\
 (forall x y,B x y=true->b x y=true) /\
 (forall p q,E p q=true->e p q=true).
Proof.
 apply rigid_rules_spec in U.
 pose proof (@closure_least atom atom_eq R (read_fact b e) U) as M.
 split.
 - destruct (clash J A ds) eqn:T;auto. exfalso. exact (M conflict T).
 - split;[intros x y;exact (M (EV x y))|intros p q;exact (M (EP p q))].
Qed.

Theorem rigid_feasibility :
 clash J A ds=false <-> exists b e,rigid_closed J A ds b e.
Proof.
 split.
 - intro N. exists B,E;now apply success_closed.
 - intros [b [e U]]. exact (proj1 (rigid_minimal U)).
Qed.

(* A diagram cocone yields a rigidly closed table by ordinary equality
   of the images of each type of element. *)
Definition vkernel f u v := Nat.eqb (vm f u) (vm f v).
Definition pkernel f p q := if pin_eq (pm f p) (pm f q) then true else false.
Lemma vkernel_spec f u v : vkernel f u v=true <-> vm f u=vm f v.
Proof. apply Nat.eqb_eq. Qed.
Lemma pkernel_spec f p q : pkernel f p q=true <-> pm f p=pm f q.
Proof. unfold pkernel. destruct (pin_eq _ _);intuition discriminate. Qed.

Variable ar:nat->nat.
Hypothesis W:okds J A ds.
Lemma kernel_rigid H f (C:cone ar J A (given ds) H f) :
 rigid_closed J A ds (vkernel f) (pkernel f).
Proof.
 destruct C as [_ [U M]]. constructor.
 - constructor.
   + intros;apply vkernel_spec;auto.
   + intros x y _ _ D. apply vkernel_spec in D;apply vkernel_spec;auto.
   + intros x y z _ _ _ D F. apply vkernel_spec in D,F;apply vkernel_spec;congruence.
 - constructor.
   + intros;apply pkernel_spec;auto.
   + intros x y _ _ D. apply pkernel_spec in D;apply pkernel_spec;auto.
   + intros x y z _ _ _ D F. apply pkernel_spec in D,F;apply pkernel_spec;congruence.
 - intros i j a T x X. destruct (W i j a T) as [I [K F]].
   apply vkernel_spec. symmetry. exact (proj1 (M i j a I K T F) x X).
 - intros i j a T p P. destruct (W i j a T) as [I [K F]].
   apply pkernel_spec. symmetry. exact (proj2 (M i j a I K T F) p P).
 - intros [i p] [j q] [I P] [K Q] D.
   apply pkernel_spec in D. apply vkernel_spec.
   change (ci (f i) p=ci (f j) q) in D.
   change (cv (f i) (head (A i) p)=cv (f j) (head (A j) q)).
   rewrite <- (i_commute (U i I) p P), <- (i_commute (U j K) q Q). now rewrite D.
 - intros i x k j y l [I X] [K Y] D.
   apply pkernel_spec in D. change (ci (f i) (Iedge x k)=ci (f j) (Iedge y l)) in D.
   rewrite (@i_edge _ _ _ (U i I) x k X),(@i_edge _ _ _ (U j K) y l Y) in D.
   inversion D;split;[reflexivity|apply vkernel_spec;auto].
 - intros i x j y I K X Y D. apply vkernel_spec in D.
   change (cv (f i) x=cv (f j) y) in D.
   destruct (v_internal (U i I) X) as [L C],(v_internal (U j K) Y) as [L' C'].
   split;[congruence|]. intros k S.
   assert (Z:length (args (A i) x)=length (args (A j) y)).
   { rewrite <- (length_map (cv (f i)) (args (A i) x)),
       <- (length_map (cv (f j)) (args (A j) y)). congruence. }
   apply pkernel_spec. change (ci (f i) (Iedge x k)=ci (f j) (Iedge y k)).
   rewrite (@i_edge _ _ _ (U i I) x k (conj (proj1 X) S)),
    (@i_edge _ _ _ (U j K) y k (conj (proj1 Y) (eq_ind _ (fun n=>k<n) S _ Z))). now rewrite D.
Qed.

Theorem forced_closure : forced ar J A ds B E.
Proof.
 intros H f T. destruct (rigid_minimal (kernel_rigid T)) as [_ [F K]].
 split.
 - intros x y _ _ I. apply vkernel_spec,F,I.
 - intros p q _ _ I. apply pkernel_spec,K,I.
Qed.

Theorem rigid_obstruction (D:clash J A ds=true) :
 ~exists H f,cone ar J A (given ds) H f.
Proof.
 intros [H [f T]]. pose proof (proj1 (rigid_minimal (kernel_rigid T))) as N.
 congruence.
Qed.
End FiniteRigid.

Definition solve_rigid ar J A ds (O:okobjs ar J A) (W:okds J A ds) :
 {b:dv->dv->bool & {e:dp->dp->bool | rigid_closed J A ds b e /\ forced ar J A ds b e}}
 + {~exists H f, cone ar J A (given ds) H f}.
Proof.
 (* Share the saturated table across the clash check and both lookups. *)
 pose (L:=closure atom_eq (rigid_rules J A ds)).
 destruct (has_fact atom_eq L conflict) eqn:T.
 - right. exact (@rigid_obstruction J A ds ar W T).
 - left. exists (fun u v=>has_fact atom_eq L (EV u v)),
                (fun p q=>has_fact atom_eq L (EP p q)).
   split;[exact (@success_closed J A ds T)|exact (@forced_closure J A ds ar W)].
Defined.
