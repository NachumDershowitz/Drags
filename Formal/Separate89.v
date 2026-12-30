(* Theorem 89 with independently named contexts and products.
   A protected parameter must retain its incoming multiplicity across
   a direct rule application. An indexed sharing step is unrestricted
   in that respect. *)
From Coq Require Import List Arith Bool Permutation.
Require Import Sharing Indexed ChurchRosser Interface Frames Covers Tests
 BoundNames Protocol NamedWeakening CutPlan Comparisons Independent Complete.
Require Transport.
Import ListNotations.
Set Implicit Arguments.

Definition separate_raw (rules:Rel named) P Q :=
 exists D E,rules D E /\ separate_plug D E P Q.
Definition separate_link rules m P Q :=
 indexed P Q \/ (separate_raw rules P Q /\ forall a,m a=true -> toll P a=toll Q a).
Definition separate_travel rules m P Q :=
 free m P /\ free m Q /\
 convert (fun X Y=>free m X /\ free m Y /\ separate_link rules m X Y) P Q.

Lemma toll_renaming D E (A:renaming D E) a : toll D a=toll E a.
Proof.
  destruct A as [f [I _]]. unfold toll,Wiring.heads. rewrite !Transport.sum_heads.
  rewrite <-(vsum_perm _ (proj1 I)),vsum_map. apply Wiring.vsum_ext.
  intros x X. change (live D x) in X.
  pose proof (proj2 (proj2 (proj2 I _ X))) as H.
  unfold args in H. rewrite <-H. symmetry. apply Transport.same_counts.
  intros y Y. rewrite <- (proj1 (proj2 I y (closed_args (well D) x y X Y))).
  reflexivity.
Qed.
Local Lemma separate_one rules m X Y :
 free m X -> free m Y -> separate_link rules m X Y -> travel rules m X Y.
Proof.
  intros A B [I|[(D&E&H&T) J]];[exact (travel_index rules A I)|].
  destruct (plug_of_separate T) as (P&Q&S&U&V).
  pose proof (free_index A (rename_index U)) as F.
  pose proof (free_index B (rename_index V)) as G.
  eapply travel_join;[exact (travel_index rules A (rename_index U))|].
  eapply travel_join;[|exact (travel_index rules G (named_sym (rename_index V)))].
  apply travel_link;[exact F|exact G|]. right. split;[now exists D,E|].
  intros a M. rewrite <- (toll_renaming U),<- (toll_renaming V). apply J;exact M.
Qed.
Local Lemma literal_one rules m X Y : link rules m X Y -> separate_link rules m X Y.
Proof.
  intros [I|[(D&E&H&T) J]];[now left|]. right. split;[|exact J].
  exists D,E. split;[exact H|]. apply common_context. exists X,Y. split;[exact T|].
  assert (I:forall P,renaming P P).
  { intro P. exists (fun x=>x). split;[|easy].
    split;[now rewrite map_id|intros;rewrite map_id;auto]. }
  split;apply I.
Qed.
Theorem separate_travel_iff rules m D E :
 separate_travel rules m D E <-> travel rules m D E.
Proof.
  split.
  - intros [F [G H]]. split;[exact F|]. split;[exact G|]. clear F G.
    induction H as [x|x y z L _ IH];[constructor|]. eapply chain;[|exact IH].
    destruct L as [[A [B K]]|[A [B K]]].
    + exact (proj2 (proj2 (separate_one A B K))).
    + apply conv_sym. exact (proj2 (proj2 (separate_one A B K))).
  - intros [F [G H]]. split;[exact F|]. split;[exact G|].
    eapply convert_weaken;[|exact H]. intros X Y [A [B K]].
    split;[exact A|]. split;[exact B|now apply literal_one].
Qed.

Definition separate_comparison rules D t p A l :=
 forall m,exact_mask D t p l m ->
 exists X Y,forms A (side false l) X /\ forms A (side true l) Y /\
            separate_travel rules m X Y.
Definition separate_comparisons rules (D:named) q t p A :=
 let e:=sample t in
 match pos e with
 | []=>forall c,In c (universe e) -> separate_comparison rules D t p A [c]
 | i::r=>forall l,incl l (universe e) -> NoDup l ->
    (forall c,In c l -> regular D q t c) ->
    minimal (i::r) (hits e) l -> length l<=length (i::r) ->
    separate_comparison rules D t p A l /\
    forall c,In c (universe e) -> ~In c l ->
    separate_comparison rules D t p A (c::l)
 end.
Definition separate_passes_test rules D E :=
 face D E /\ exists q,groups D q /\ forall t p A,
    family D q t -> NoDup (universe (sample t)) ->
    private D E p -> copies D E t p A -> separate_comparisons rules D q t p A.
Definition separate_presentation (rules eqns:Rel named) :=
 forall D E,eqns D E -> separate_passes_test rules D E \/
 convert (separate_step (fun x y=>rules x y /\ separate_passes_test rules x y)) D E.

Lemma separate_comparison_iff rules D t p A l :
 separate_comparison rules D t p A l <-> comparison rules D t p A l.
Proof.
  unfold separate_comparison,comparison.
  split;intros H m M;destruct (H m M) as (X&Y&U&V&K);exists X,Y.
  all: split;[exact U|];split;[exact V|];now apply separate_travel_iff.
Qed.
Lemma separate_comparisons_iff rules D q t p A :
 separate_comparisons rules D q t p A <-> comparisons rules D q t p A.
Proof.
  unfold separate_comparisons,comparisons. destruct (pos (sample t)) as [|i r].
  - split;intros H c C;apply separate_comparison_iff;auto.
  - split;intros H l I N G M L;destruct (H l I N G M L) as [U V].
    all: split;[now apply separate_comparison_iff|].
    all: intros c C B;apply separate_comparison_iff;auto.
Qed.
Theorem separate_test_iff rules D E :
 separate_passes_test rules D E <-> passes_test rules D E.
Proof.
  split;intros [F [q [Q H]]].
  all: split;[exact F|];exists q;split;[exact Q|].
  all: intros t p A T N P C;apply separate_comparisons_iff;auto.
Qed.

Local Lemma selected_steps_iff rules D E :
 separate_step (fun x y=>rules x y /\ separate_passes_test rules x y) D E <->
 named_steps (fun x y=>rules x y /\ passes_test rules x y) D E.
Proof.
  rewrite <- separate_step_iff. split;intros [I|(X&Y&[R S]&B)];try now left.
  all: right;exists X,Y;split;[|exact B];split;[exact R|now apply separate_test_iff].
Qed.
Theorem separate_presentation_iff rules eqns :
 separate_presentation rules eqns <-> presentation rules eqns.
Proof.
  split;intros H D E G;destruct (H D E G) as [T|C].
  all: try now left;apply separate_test_iff.
  all: right;eapply convert_weaken;[|exact C];intros x y B;now apply selected_steps_iff.
Qed.

Theorem separate_theorem89 (eqns rules:Rel named) :
 variants rules -> separate_modulo rules -> separate_presentation rules eqns ->
 (forall l r,rules l r -> separate_cong eqns l r) ->
 forall D E,separate_cong eqns D E <-> separate_joins rules D E.
Proof.
  intros R C T S D E. rewrite separate_cong_iff,separate_joins_iff.
  apply theorem89;[exact R|now apply separate_modulo_iff|now apply separate_presentation_iff|].
  intros l r B. apply separate_cong_iff. now apply S.
Qed.
