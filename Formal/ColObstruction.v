(* A finite separating cocone and the cycle obstruction.
   Only the rooted paths starting in a forced-open class matter.
   The conclusion excludes even a weakly initial cocone. *)
Require Import ColBase ColFactor ColModel.
Set Implicit Arguments.

Section Obstruction.
Context {ar J A ds b e Q g c}
 (O:okobjs ar J A) (C:rigid_closed J A ds b e) (F:forced ar J A ds b e)
 (M:quotient ar J A b e Q g) (S:classes ar Q (requirements J A g) c).

Theorem compact_cone :
 cone ar J A (given ds) (@compact Q c) (coneof (g:=g) unitmap).
Proof.
 assert (L:fresh_leaves Q).
 { intros x y a X Y U V. exact (qfree M x y X Y U V). }
 exact (givecone C M (compact_object (qo M) S)
   (promotes (compact_good (qo M) S) L (compact_rigid (qo M) S))
   (compact_respects (qo M) (req_live M) S)).
Qed.

Lemma compact_separates i x a (L:label Q (cv (g i) x)=inr a) :
 separated ar J A (given ds) i x (@compact Q c) (coneof (g:=g) unitmap).
Proof.
 split;[exact compact_cone|].
 intros j y U Y E. change (cv (g j) y=cv (g i) x) in E.
 pose proof (proj1 (ri (qa M j U) Y)) as T.
 destruct (proj2 Y) as (k&K). congruence.
Qed.

Theorem cycle_bars : danger Q c -> ~exists P f,weak ar J A (given ds) P f.
Proof.
 intros (u&a&U&L&Z). destruct (qcover M u U) as ([i x]&[I X]&B).
 change (cv (g i) x=u) in B. subst u.
 change (In i J) in I. change (live (A i) x) in X.
 apply (diagram_cycle_obstruction O I X (compact_separates i x L) Z).
 intros P f V.
 pose proof (fact_arrow O F M V) as A0.
 pose proof (fact_respects F M V) as B0.
 eexists. split;[exact (simulate (qo M) S (proj1 V) A0 B0)|].
 split;[exact (c_live S _ U)|].
 pose proof (c_force S (proj1 V) A0 B0 _ U) as Y.
 rewrite (through_x F M V i x I X) in Y. exact (bisim_sym Y).
Qed.
End Obstruction.

