(* A physical occurrence board and its finite family of terminal choices.
   Each drawn row projects onto the physical output. Composing with
   bisimulation of the physical output allows the individual redirects
   to choose different representatives of a common pointed value. *)
From Coq Require Import List Arith Lia.
Require Import Sharing Indexed Interface RootMaps Frames Single Draw Stack
 StackProject OccurrencePairing OccurrencePresent OccurrenceTrace.
Set Implicit Arguments.

Section Trace.
Context {D C G:graph} {B:board} {xs:list nat} {P:named} {f:plan}
  {back:nat->nat} {next:nat->nat->address}.
Variables (d:graph_ok D) (o:order_of D xs) (c:graph_ok C)
 (A:board_ok D C G B) (T:trace D C G B xs P f back next).
Let J:=OccurrencePresent.present d o.
Let O:=output G B.
Let S:=proj1 A.
Let good:=output_ok (proj1 (proj2 A)) (proj1 (proj2 (proj2 A))).

Definition physical (u:address) :=
 match u with inl x=>project D xs x | inr z=>back z end.
Lemma physical_addr a x (X:owns_at xs back a x) :
 physical (addr J a)=x.
Proof.
 destruct a as [n|z];[|exact X].
 change (nth_error xs n=Some x) in X.
 destruct (present_at d o n X) as [U [V K]].
 assert (H:seek J n=unit_copy D n).
 { unfold J. rewrite <-V at 1. apply lookup;auto. }
 change (project D xs (seek J n)=x).
 now rewrite H,copy_project,(nth_error_nth xs n 0 X).
Qed.
Lemma landing_value a x (X:landing G B xs back a x) :
 bisim O O (resolve G B x) (physical (addr J a)).
Proof.
 destruct X as [u [U H]]. now rewrite (physical_addr a _ U).
Qed.
Lemma old_successor i x (I:i<count f) (X:live D x) :
 bisim O O (resolve G B x) (physical (follow f J i x)).
Proof.
 pose proof (deletion T x X) as H.
 assert (K:keep B x=true -> bisim O O (resolve G B x) (project D xs x)).
 { intro U. rewrite (old_project D xs x X), (resolve_id _ _ _ U).
   apply bisim_refl;[exact good|apply output_live;split;[exact (proj1 (part_left S x X))|exact U]]. }
 unfold follow.
 change (label J x) with (label D (project D xs x)).
 rewrite (old_project D xs x X).
 destruct (label D x) as [n|a] eqn:Y;[apply K;now rewrite <-H|].
 destruct (remove_label f a) eqn:F.
 - exact (landing_value (incoming_route T x I X Y F)).
 - apply K. rewrite <-H. simpl. now rewrite F.
Qed.

Section Row.
Context {i:nat} {U:named} {b:chart}.
Variables (I:i<count f) (R:local_draw f J i U b).
Definition related_row x y :=
 exists u,node f J i u /\ place b 0 u=y /\ bisim O O x (physical u).
Lemma child u v (N:node f J i u) (E:In v (edges f J i u)) :
 node f J i v.
Proof.
 exact (@read_edge (single f i) J U b 0 u v R (Nat.lt_0_succ 0) N E).
Qed.
Lemma row_step u (N:node f J i u) :
 live O (physical u) /\ label O (physical u)=atnode f J i u /\
 Forall2 related_row (args O (physical u)) (map (place b 0) (edges f J i u)).
Proof.
 destruct u as [x|z].
 - destruct N as [X K].
   pose proof (project_live o x X) as Y.
   change (retained f (label D (project D xs x))=true) in K.
   rewrite (deletion T _ Y) in K.
   destruct (part_left S _ Y) as [H V].
   split;[apply output_live;exact (conj H K)|]. split;[exact V|].
   change (Forall2 related_row (map (resolve G B) (args G (project D xs x)))
             (map (place b 0) (map (follow f J i) (args D (project D xs x))))).
   pose proof (proj2 (proj2 (proj1 (proj2 S) _ Y))) as E. rewrite map_id in E.
   rewrite <-E,map_map. apply paired_map.
   intros t M. exists (follow f J i t). split.
   + apply (child (inl x)).
     * split;[exact X|]. change (retained f (label D (project D xs x))=true).
       now rewrite (deletion T _ Y).
     * apply in_map. exact M.
   + split;[reflexivity|]. exact (old_successor t I (closed_args d _ _ Y M)).
 - destruct (outside_ok T z I N) as [X [K [L H]]].
   destruct (part_right S _ X) as [Y V].
   split;[apply output_live;exact (conj Y K)|]. split;[exact (eq_trans V (eq_sym L))|].
   change (Forall2 related_row (map (resolve G B) (args G (back z)))
           (map (place b 0) (map (addr J) (successors f i z)))).
   pose proof (proj2 (proj2 (proj2 (proj2 S) _ X))) as E. rewrite map_id in E.
   rewrite <-E,H,!map_map. apply paired_map.
   intros t M. exists (addr J (next i t)). split.
   + apply (child (inr z));[exact N|]. cbn [edges]. rewrite H.
     now apply in_map,in_map.
   + split;[reflexivity|].
     exact (landing_value (context_route T _ I (closed_args c _ _ X M))).
Qed.
Lemma row_simulation : simulation O U related_row.
Proof.
 intros x y [u [N [<- V]]].
 destruct (bisim_step V) as [X [_ [A1 A2]]].
 destruct (local_node R u N) as [Y [L H]].
 destruct (row_step u N) as [_ [M E]].
 split;[exact X|]. split;[exact Y|]. split;[congruence|].
 rewrite H. eapply all_mono;[|exact (all_chain A2 E)].
 intros p q [t [P1 [v [N1 [J1 T1]]]]].
 exists v. split;[exact N1|]. split;[exact J1|]. exact (bisim_trans P1 T1).
Qed.
Lemma physical_value u (N:node f J i u) : bisim O U (physical u) (place b 0 u).
Proof.
 exists related_row. split;[exact row_simulation|].
 exists u. split;[exact N|]. split;[reflexivity|].
 exact (bisim_refl good _ (proj1 (row_step u N))).
Qed.
Lemma physical_onto x (X:live O x) : exists u,node f J i u /\ physical u=x.
Proof.
 apply output_live in X. destruct X as [X K]. destruct (part_cases S x X) as [Y|Y].
 - exists (inl x). split;[|exact (old_project D xs x Y)]. split;[apply old_live;exact Y|].
   change (retained f (label D (project D xs x))=true).
   now rewrite (old_project D xs x Y),(deletion T _ Y).
 - destruct (outside_all T x I Y K) as [z [Z E]]. exists (inr z);exact (conj Z E).
Qed.
Lemma row_values : equal_values O U.
Proof.
 split.
 - intros x X. destruct (physical_onto x X) as [u [N <-]].
   exists (place b 0 u);now apply physical_value.
 - intros y Y. destruct (local_all R y Y) as [u [N <-]].
   exists (physical u);now apply physical_value.
Qed.
Lemma from_output x (X:rooted P x) : exists y,mates P U x y /\ bisim P U x y.
Proof.
 destruct (register_out T X) as [a [v [H [M V]]]].
 destruct (root_in R _ H) as [Z [Y [L K]]].
 exists (locate b 0 a). split.
 - unfold mates;split;[exact X|]. split;[exact Y|]. split;auto.
 - rewrite (location _ _ R Z).
   eapply bisim_trans;[exact V|]. rewrite <- (physical_addr a _ M).
   apply physical_value. exact (@point (single f i) J 0 a Z).
Qed.
Lemma to_output y (Y:rooted U y) : exists x,mates P U x y.
Proof.
 destruct (root_out R Y) as [a [H _]].
 destruct (register_in T _ H) as [x [X [J1 J2]]].
 exists x. exact (conj X (conj Y (conj J1 J2))).
Qed.
Theorem row_indexed : indexed P U.
Proof.
 split;[exact (value_compose (covers_output T) row_values)|]. split.
 - split;[|exact to_output]. intros x X. destruct (from_output X) as [y [H _]]. now exists y.
 - intros x y M. destruct (from_output (proj1 M)) as [z [V U1]].
   now rewrite (mate_unique M V).
Qed.
End Row.
End Trace.

Theorem trace_draw D C G B xs P f back next
 (d:graph_ok D) (o:order_of D xs) (c:graph_ok C) (A:board_ok D C G B)
 (T:trace D C G B xs P f back next)
 (S:forall i,i<count f -> sound_plan (single f i) (OccurrencePresent.present d o)) :
 family_draw f (OccurrencePresent.present d o) P.
Proof.
 intros i I. destruct (plan_drawn (S i I)) as [U [b [H K]]].
 exists U. split;[exists b;auto|]. exact (@row_indexed D C G B xs P f back next d o c A T i U b I H).
Qed.
