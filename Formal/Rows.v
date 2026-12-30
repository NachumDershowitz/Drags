(* A distinguished positive traversal is enough for the row indexed
   by a lost root. The other choices in that row can be arbitrary. *)
From Coq Require Import List Arith Bool Lia.
Require Import Sharing Indexed Interface Frames Draw Single Stack BoundNames
 Inner OccurrencePairing OccurrencePresent OccurrenceTrace
 BlockLoads BlockStage Joint BlockWitness Keys.
Import ListNotations.
Set Implicit Arguments.

Definition choose_pair := ((nat->address)*(nat->address))%type.
Lemma select_finite {A:Type} (default:A) (l:list nat) (P:nat->A->Prop) :
 (forall n, In n l -> exists t,P n t) ->
 exists f:nat->A,forall n,In n l -> P n (f n).
Proof.
 induction l as [|x l IH];intro H.
 - exists (fun _=>default). intros n [].
 - destruct (H x (or_introl eq_refl)) as [t T].
   destruct (IH ltac:(intros;apply H;now right)) as [f F].
   exists (fun n=>if Nat.eq_dec n x then t else f n).
   intros n N. destruct Nat.eq_dec;[subst;auto|]. apply F. destruct N;[congruence|auto].
Qed.
Definition variable G x := match label G x with inr a=>a | inl _=>0 end.
Definition active G W := filter (fun x=>negb (keep W x)) (verts G).
Definition relevant G W := map (variable G) (active G W).
Definition deleted G W a := if in_dec Nat.eq_dec a (relevant G W) then true else false.
Lemma relevant_spec L C G B l (A:board_ok L C G B) :
 In l (relevant L B) <-> bound L B l.
Proof.
 unfold relevant,active. rewrite in_map_iff. split.
 - intros [x [<- X]]. apply filter_In in X as [X K]. apply negb_true_iff in K.
   exists x;split;auto. split;auto. unfold variable.
   destruct (label L x) as [i|i] eqn:T;auto. pose proof (keep_internal A x X T);congruence.
 - intros [x [X [T K]]]. exists x. split;[unfold variable;now rewrite T|].
   apply filter_In;split;auto. apply negb_true_iff;auto.
Qed.
Lemma deleted_spec L C G B l (A:board_ok L C G B) :
 deleted L B l=true <-> bound L B l.
Proof. rewrite <- (relevant_spec l A). unfold deleted. destruct in_dec;intuition congruence. Qed.
Lemma remove_law L C G B x (A:board_ok L C G B) (X:live L x) :
 (match label L x with inl _=>true | inr l=>negb (deleted L B l) end)=keep B x.
Proof.
 destruct (label L x) as [i|l] eqn:T;[symmetry;exact (keep_internal A x X T)|].
 destruct (keep B x) eqn:K.
 - destruct (deleted L B l) eqn:M;auto.
   apply (deleted_spec l A) in M as [y [Y [Z U]]].
   destruct A as [S [_ [_ [[F _] _]]]].
   destruct (part_left S _ X) as [I J],(part_left S _ Y) as [P Q].
   pose proof (F _ _ I P ltac:(congruence));congruence.
 - apply negb_false_iff. apply (deleted_spec l A). exists x;auto.
Qed.
Section Pair.
Context {L R C G H:graph} {B V:board} {a:pairs}.
Variable O:BlockStage.operation L R C G H B V a.
Variable F:occurrence_face L R (map fst a) (map snd a).
Lemma remove_other x (X:live R x) :
 (match label R x with inl _=>true | inr l=>negb (deleted L B l) end)=keep V x.
Proof.
 destruct (label R x) as [i|l] eqn:T;[symmetry;exact (keep_internal (right_board O) x X T)|].
 destruct (proj2 (proj1 (proj2 F) l) (ex_intro _ x (conj X T))) as [y [Y Z]].
 pose proof (remove_law y (left_board O) Y) as M. rewrite Z in M. rewrite M.
 pose proof (coordinated O y x Y X ltac:(congruence)) as W.
 unfold keep,Wiring.keep;destruct (B y),(V x);intuition congruence.
Qed.
Definition correct (r:choose_pair) :=
 (forall x,live C x -> ctx_ok_at a C G H B V x (fst r x)) /\
 (forall l,bound L B l -> input_ok_at L R a C G H B V l (snd r l)).
Definition evidence n (r:choose_pair) :=
 (exists z,live C z /\ exists x,In x (args C z) /\ fst r x=inl n) \/
 (exists l,deleted L B l=true /\ positive L l /\ snd r l=inl n).
Definition row_needed n :=
 exists v w, nth_error a n=Some (v,w) /\ keep B v=true /\ 0<block_load C G B V v w.
Definition good_row n r := correct r /\ (row_needed n -> evidence n r).
End Pair.
