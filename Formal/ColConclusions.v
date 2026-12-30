(* Decision interfaces and size of the actual object returned by the
   positive construction, including comparison to every weak colimit. *)
Require Export ColDecision ColSize ColBounds.
Set Implicit Arguments.
Inductive status:= NonePossible | ConeAlone | HasColimit.
Definition classify {ar J A ds} (d:Verdict ar J A ds) :=
 match d with
 | Impossible _=>NonePossible
 | OnlyCone _ _=>ConeAlone
 | Universal _=>HasColimit
 end.
Section Specifications.
Context {ar J A ds} (O:okobjs ar J A) (W:okds J A ds).
Definition answer:=classify (decide_colimit O W).
Let can:=exists H f,cone ar J A (given ds) H f.
Let w:=exists H f,weak ar J A (given ds) H f.
Let u:=exists H f,colim ar J A (given ds) H f.
Lemma forget_unique : u->w.
Proof. intros [P [f U]]. exists P,f;exact (proj1 U). Qed.
Lemma forget_weak : w->can.
Proof. intros [P [f U]]. exists P,f;exact (proj1 U). Qed.
Theorem decision_exact :
 (answer=NonePossible <-> ~can) /\
 (answer=ConeAlone <-> can /\ ~w) /\
 (answer=HasColimit <-> u) /\ (w<->u).
Proof.
 pose proof forget_weak as A0;pose proof forget_unique as B0.
 unfold answer. destruct (decide_colimit O W) as [N|H f Z N|P g K];cbn [classify].
 - change (~can) in N;intuition discriminate.
 - assert (Y:can) by (exists H,f;exact Z). change (~w) in N;intuition discriminate.
 - assert (Y:u) by (exists P,g;exact K). intuition discriminate.
Qed.
End Specifications.
Section Sizes.
Context {ar J A ds b e Q g c n}
 (O:okobjs ar J A) (C:rigid_closed J A ds b e) (F:forced ar J A ds b e)
 (M:quotient ar J A b e Q g) (S:classes ar Q (requirements J A g) c)
 (T:stop Q c n).
Let xs:=places Q c n.
Let P:=@expansion Q c xs.
Let k:=@coneof g (@insert xs).
Definition cardinality:=length (verts Q)+ColPaths.total (verts Q) (spare Q c n).
Theorem construction_size: length (verts P)=cardinality.
Proof.
 change (length (seq 0 (length xs))=cardinality).
 rewrite length_seq;exact (places_size Q c n).
Qed.
Theorem size_optimal H f (U:weak ar J A (given ds) H f):
 cardinality<=length (verts H) /\
 (colim ar J A (given ds) H f <->
   length (verts H)=cardinality /\ length (rts H)=length (rts P)).
Proof.
 pose proof (exp_colimit O C F M S (places_once c _ (proj1 (qo M))) (places_spec (qo M) S T)) as K.
 rewrite <- construction_size. split;[exact (weak_minimum K U)|exact (weak_exactly_minimal K U)].
Qed.
End Sizes.
