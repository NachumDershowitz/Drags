(* Physical product closure for occurrence frames. The count equations,
   not the decomposition into rows, are hypotheses of this lemma. *)
From Coq Require Import List Arith Bool Lia.
Require Import Sharing Indexed Interface Frames Stack Single Draw
 Occurrence89 OccurrencePairing OccurrencePresent OccurrenceRender OccurrenceTrace
 OccurrenceSound BlockLoads BlockStage Joint Keys KeyMatch Rows RowPlan Choices
 BuildTrace SupportRows Ledger OrderBridge.

Set Implicit Arguments.
Section Products.
Context {L R C G H:graph} {B V:board} {a b:pairs}
 {key:nat->address} {r:nat->choose_pair}.
Variable O:BlockStage.operation L R C G H B V a.
Variable K:keys C G B V a b key.
Variable W:forall i,i<S (length a) -> @good_row L R C G H B V a i (r i).
Let f:=makeplan L C B a b key r.
Lemma row_family D J A xs P (d:graph_ok D) (o:order_of D xs)
 (M:board_ok D C J A) (T:trace D C J A xs P f (back key) (entry r)) :
 family_draw f (OccurrencePresent.present d o) P.
Proof.
 apply (trace_draw (common_good O) M T).
 apply (trace_sound d o (common_good O) T).
 - exists (fun _=>occupants C B b key). intros;reflexivity.
 - exact (@edge_targets L R C G H B V a b key r W).
 - intros i x l J0 X U T0. exact (@label_targets L R C G H B V a b key r O W i l J0 T0).
 - intros i n t k I A0. destruct t as [m|z];[exact Logic.I|].
   exact (@ledger_external C B b key n z k A0).
 - intros n t k U. exact (proj2 (proj2 (proj1 (ledger_at b key n t k) U))).
 - intros n m u j k A0 B0. exact (@ledger_inj C G B V a b key K n m u j k A0 B0).
Qed.
End Products.

Theorem physical_inner L R C G H B V a b
 (O:BlockStage.operation L R C G H B V a) (N:BlockStage.residual C G H B V a b)
 (d:graph_ok L) (l:order_of L (map fst a))
 (e:graph_ok R) (u:order_of R (map snd a))
 (p:graph_ok (output G B)) (s:order_of (output G B) (map fst b))
 (q:graph_ok (output H V)) (t:order_of (output H V) (map snd b)) :
 face (OccurrencePresent.present d l) (OccurrencePresent.present e u) ->
 inner_plan (OccurrencePresent.present d l) (OccurrencePresent.present e u)
   (OccurrencePresent.present p s) (OccurrencePresent.present q t).
Proof.
 intro A. apply present_face in A.
 destruct (choose_key O N) as [k K]. destruct (choose_rows O A) as [r W].
 exists (makeplan L C B a b k r). split.
 - exact (@supported_rows L R C G H B V a b k r O K W d l).
 - split.
   + exact (@row_family L R C G H B V a b k r O K W _ _ _ _ _ d l
      (left_board O) (@left_trace L R C G H B V a b k r O K W p s)).
   + exact (@row_family L R C G H B V a b k r O K W _ _ _ _ _ e u
      (right_board O) (@right_trace L R C G H B V a b k r O A K W q t)).
Qed.
