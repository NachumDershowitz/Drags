(* A test on actual labelled graphs, with no assumptions on the resulting
   term, the substitution, or how many extra term components are available. *)
From Coq Require Import Arith List.
Require Import Terms TermsForward.
Import TermDrag NamedTrees ListNotations.

Definition frame_at K z C (w:W.Board) i o :=
 match K with
 | root => o=i
 | down a f D g =>
    exists k, view (shape C) (fill (down a f D g) (spr z)) o k /\
     incl k (W.names C) /\
     (forall x b, In x k -> W.lbl C x=inr b ->
       if Nat.eq_dec b z then w x=Some i else w x=None)
 end.

Record inequality_side K z p P C G (w:W.Board) i o : Prop := {
  pattern_tree : encoded P p i;
  legal_extension : product_data G C P w i;
  distinct_targets : injective w;
  actual_copies : exists ts hs vs,
    views (shape C) (kids ts) hs vs /\ incl vs (W.names C) /\
    (forall x, In x vs -> w x=None) /\
    (forall x a, In x (W.names P) -> W.lbl P x=inr a ->
       exists y, w x=Some y /\ In y hs);
  located_hole : frame_at K z C w i o
}.

Definition initial_agreement P Q C D (w v:W.Board) :=
 forall x y a, In x (W.names P) -> In y (W.names Q) ->
  W.lbl P x=inr a -> W.lbl Q y=inr a ->
  forall i j, w x=Some i -> v y=Some j -> Sg.bisim C D i j.

Fixpoint forest_list (f:forest) : list tree :=
 match f with empty => [] | join t tail => t :: forest_list tail end.

Fixpoint position(K:context) : list nat :=
 match K with
 | root => []
 | down a f D g => length (forest_list f) :: position D
 end.
