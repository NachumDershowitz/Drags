(* Sharpness on actual diagrams, including zero and singleton quotients.
   The first quotient's size is independent of the choice of representatives
   or implementation of the two rigid equivalence tables. *)
Require Export ColSharp.
Import ListNotations.
Set Implicit Arguments.
Definition initial_size ar J A ds n :=
 exists b e Q g, rigid_closed J A ds b e /\ forced ar J A ds b e /\
 quotient ar J A b e Q g /\ length (verts Q)=n.

Section Independent.
Context {ar J A ds} (O:okobjs ar J A)
 {P f} (Z:cone ar J A (given ds) P f).
Lemma solved {b e Q g} (F:forced ar J A ds b e) (M:quotient ar J A b e Q g) :
 exists c,classes ar Q (requirements J A g) c.
Proof.
 destruct (solve_values (qo M) (req_live M)) as [[c S]|N];[eauto|].
 exfalso;apply N. exists P,(@fact J A g f).
 exact (conj (proj1 Z) (conj (fact_arrow O F M Z) (fact_respects F M Z))).
Qed.
Lemma size_le m n (I:initial_size ar J A ds m) (K:initial_size ar J A ds n): m<=n.
Proof.
 destruct I as (b&e&Q&g&C&F&M&<-).
 destruct K as (b'&e'&Q'&g'&C'&F'&M'&<-).
 destruct (solved F M) as [c S].
 pose proof (compact_cone C M S) as Y.
 rewrite <- (length_map (cv (@fact J A g' (@coneof g unitmap))) (verts Q')).
 apply NoDup_incl_length;[exact (once (proj1 (qo M)))|].
 intros x X. destruct (qcover M x X) as [u [U <-]].
 apply in_map_iff. exists (vm g' u). split;[exact (through_v F' M' Y U)|].
 exact (rv (qa M' _ (proj1 U)) _ (proj2 U)).
Qed.
Theorem provisional_unique m n (I:initial_size ar J A ds m) (K:initial_size ar J A ds n):m=n.
Proof. exact (Nat.le_antisymm _ _ (size_le I K) (size_le K I)). Qed.
End Independent.

Lemma arity_cap ar d Q (H:object ar Q) (L:forall a,ar a<=d)
 x (X:live Q x):length (args Q x)<=d.
Proof.
 destruct (label Q x) as [a|a] eqn:T.
 - rewrite (proj1 (proj2 H) _ _ X T);apply L.
 - rewrite (leaf (proj1 H) _ X T);cbn;lia.
Qed.
Theorem universal_upper {ar J A ds P f d N}
 (O:okobjs ar J A) (I:initial_size ar J A ds N)
 (B:forall a,ar a<=d) (U:colim ar J A (given ds) P f):
 length (verts P)<=N+extra N d.
Proof.
 destruct I as (b&e&Q&g&C&F&M&<-).
 destruct (solved O (proj1 (proj1 U)) F M) as [c S].
 destruct (cutoff_fast (qo M) S) as [Y|T].
 - exfalso;apply (cycle_bars O C F M S Y). exists P,f;exact (proj1 U).
 - pose proof (exp_colimit O C F M S (places_once c _ (proj1 (qo M)))
                 (places_spec (qo M) S T)) as H.
   eapply Nat.le_trans;[exact (weak_minimum U (proj1 H))|].
   change (length (seq 0 (length (places Q c (length (verts Q)))))<=length (verts Q)+extra (length (verts Q)) d).
   rewrite length_seq. pose proof (arity_cap (qo M) B) as L.
   destruct d as [|[|d]].
   + rewrite (nullary_size (qo M) S T L);lia.
   + exact (unary_size (qo M) S T L).
   + exact (@branching_size _ _ _ _ _ (qo M) S T (2+d) ltac:(lia) L).
Qed.
Definition attains N d (A:nat->graph) :=
 okobjs (ranks d) ColExamples.indices A /\ okds ColExamples.indices A legs /\
 initial_size (ranks d) ColExamples.indices A legs N /\
 exists P f,colim (ranks d) ColExamples.indices A (given legs) P f /\
 length (verts P)=N+extra N d /\
 (forall H h, weak (ranks d) ColExamples.indices A (given legs) H h -> N+extra N d<=length (verts H)).

Theorem positive_attainment N d (L:0<N):exists k o,attains N d (diagram d k o).
Proof.
 destruct (maximized N d L) as (k&o&D&T&M).
 exists k,o. split;[apply diagram_objects;exact D|]. split;[apply diagram_maps;exact D|].
 split.
 - exists same_v,same_p,(provisional d k o),embed_all. split;[apply first_closed;exact D|].
   split;[apply first_forced;exact D|]. split;[apply first_quotient;exact D|].
   change (length (seq 0 (S k+o))=N);rewrite length_seq;auto.
 - destruct (@span_colimit d k o D) as (P&f&U&E).
   exists P,f. rewrite M,T. split;[exact U|]. split;[exact E|].
   intros H h W;rewrite <-E;exact (weak_minimum U W).
Qed.

Definition nil_drag:= Graph [] (fun x=>inr x) (fun _=>[]) (fun _=>0).
Definition nil_span (_:nat):graph:=nil_drag.
Lemma no_live x:~live nil_drag x.
Proof. exact (fun X=>X). Qed.
Lemma no_pin p:~valid nil_drag p.
Proof. destruct p;intros [V _];exact V. Qed.
Lemma nil_obj d:object (ranks d) nil_drag.
Proof.
 split;[constructor;[constructor|intros x y X;contradiction|reflexivity]|].
 split;[intros x a X;contradiction|intros x X;contradiction].
Qed.
Lemma nil_arrow G : arrow nil_drag G unitmap.
Proof.
 constructor.
 - intros x X;contradiction.
 - intros x [X _];contradiction.
 - reflexivity.
 - intros p X;contradiction (no_pin p X).
 - intros p X;contradiction (no_pin p X).
 - intros x y a X;contradiction.
Qed.
Lemma nil_same m n : same nil_drag m n.
Proof. split;[intros x X;contradiction|intros p X;contradiction (no_pin p X)]. Qed.
Lemma nil_closed : rigid_closed ColExamples.indices nil_span legs same_v same_p.
Proof.
 constructor.
 - constructor;intros;rewrite same_v_spec in *;congruence.
 - constructor;intros;rewrite same_p_spec in *;congruence.
 - intros i j a D x X;contradiction.
 - intros i j a D p X;contradiction (no_pin p X).
 - intros p q [_ X];contradiction (no_pin (snd p) X).
 - intros i x k j y l [_ [X _]];contradiction.
 - intros i x j y I J [X _];contradiction.
Qed.
Lemma nil_quotient d : quotient (ranks d) ColExamples.indices nil_span same_v same_p nil_drag embed_all.
Proof.
 constructor;[apply nil_obj| | | | | | |].
 - intros i I. constructor.
   + intros x X;contradiction.
   + intros x [X _];contradiction.
   + reflexivity.
   + intros p X;exact X.
   + reflexivity.
 - intros;apply iff_sym,same_v_spec.
 - intros;apply iff_sym,same_p_spec.
 - intros x X;contradiction.
 - intros x k [X _];contradiction.
 - intros x [X _];contradiction.
 - intros x y a X;contradiction.
Qed.
Lemma nil_colimit d:colim (ranks d) ColExamples.indices nil_span (given legs) nil_drag embed_all.
Proof.
 split.
 - split.
   + split;[apply nil_obj|]. split;[intros i I;apply nil_arrow|intros;apply nil_same].
   + intros H f Z. exists unitmap;split;[apply nil_arrow|intros;apply nil_same].
 - intros;apply nil_same.
Qed.
Lemma zero_attainment d : attains 0 d nil_span.
Proof.
 assert (Z:extra 0 d=0) by (destruct d as [|[|d]];reflexivity).
 split;[intros i I;apply nil_obj|]. split.
 - intros i j a [R|[R|[]]];inversion R;subst;split;[simpl;auto|split;[simpl;auto|apply nil_arrow]|simpl;auto|split;[simpl;auto|apply nil_arrow]].
 - split.
   + exists same_v,same_p,nil_drag,embed_all. split;[apply nil_closed|].
     split;[|split;[apply nil_quotient|auto]].
     intros H f Y;split;[intros u v [_ X];contradiction|intros u v [_ X];contradiction (no_pin (snd u) X)].
   + exists nil_drag,embed_all. split;[apply nil_colimit|]. rewrite Z. split;[auto|intros;lia].
Qed.

Theorem sharp_maximum N d :
 (forall ar J A ds P f,okobjs ar J A->initial_size ar J A ds N->
  (forall a,ar a<=d)->colim ar J A (given ds) P f->
  length (verts P)<=N+extra N d) /\ (exists A,attains N d A).
Proof.
 split;[intros; eapply universal_upper;eassumption|].
 destruct N as [|N];[exists nil_span;apply zero_attainment|].
 destruct (positive_attainment d (Nat.lt_0_succ N)) as (k&o&X).
 exists (diagram d k o);exact X.
Qed.
