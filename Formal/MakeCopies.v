(* Simultaneous drawings for the two sides of a finite family. *)
From Coq Require Import List Arith.
Require Import Sharing Indexed ChurchRosser Interface Frames Draw Tests
 Layout CutPlan MakeTrial Comparisons.
Set Implicit Arguments.

Theorem make_copies f q l D E t p :
 face D E -> sound_plan f D -> groups D q -> allocation f q l ->
 specifies f q l t -> family D q t -> exists A, copies D E t p A.
Proof.
  intros F S Q L T H.
  assert (W:forall c, In c (universe (sample t)) -> sound_plan (slice D t p c) D).
  { intros c C. exact (slice_sound p c S Q L T H C). }
  unfold copies. clear S Q L T H.
  revert W. generalize (universe (sample t)).
  induction l0 as [|u us IH]; intro W.
  - exists (fun _=>D). intros c C. contradiction.
  - destruct (IH (fun c C=>W c (or_intror C))) as [B U].
    pose proof (W u (or_introl eq_refl)) as G.
    destruct (plan_drawn G) as [X M]. destruct (plan_available G F) as [Y N].
    exists (fun w:piece=>if Nat.eq_dec (fst w) u
                   then if snd w then Y else X else B w).
    intros c C. cbn [fst snd]. destruct (Nat.eq_dec c u) as [->|K];[auto|].
    apply U. destruct C as [E'|C];[congruence|assumption].
Qed.
