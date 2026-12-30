(* Full rewriting, allowing partial products in the congruence.
   Use the unrestricted signature invariant after forgetting fullness. *)
From Coq Require Import List Arith Bool.
Require Import Sharing ChurchRosser Indexed Interface Frames BoundNames Protocol
 Sig89 OccurrencePairing OccurrencePresent BlockStage Occurrence89
 OccurrenceCalculus FullCalculus FullRewriting.
Require OccurrenceSignature.
Set Implicit Arguments.

Section Ranked.
Variable s:signature.
Definition declared_in (A:family) :=
 forall D E a,A D E a -> within s D /\ within s E.
Definition confluent_in (A:family) :=
 forall X P Q,within s (graph_of X) -> path (rewrite A) X P ->
 path (rewrite A) X Q -> joins_at A P Q.

Lemma rewrite_in A (T:declared_in A) D E (K:rewrite A D E) : within s D <-> within s E.
Proof.
 destruct K as [I|[L [R [P [Q [U [[m B] [Y Z]]]]]]]];[exact (indexed_signature s I)|].
 rewrite (indexed_signature s (rename_index Y)),(indexed_signature s (rename_index Z)).
 apply (@OccurrenceSignature.stage_in s everything true m L R P Q (FullCalculus.forget_guard B)).
 destruct (@OccurrenceSignature.rules_in s A T L R U);tauto.
Qed.
Lemma convert_in A (T:declared_in A) D E (K:convert (rewrite A) D E) :
 within s D -> convert (typed s (rewrite A)) D E /\ within s E.
Proof.
 induction K as [D|D M E J H IH];intro Y;[split;auto;constructor|].
 assert (Z:within s M).
 { destruct J as [J|J];[apply (proj1 (rewrite_in T J))|apply (proj2 (rewrite_in T J))];auto. }
 destruct (IH Z) as [U W]. split;auto. eapply go;[|exact U].
 unfold converse_union,typed in *. tauto.
Qed.


Lemma path_in A (T:declared_in A) D E (K:path (rewrite A) D E) :
 within s D -> path (typed s (rewrite A)) D E /\ within s E.
Proof.
 exact (@typed_path s (rewrite A) (@rewrite_in A T) D E K).
Qed.
Lemma confluence_in A (T:declared_in A) (C:confluent_in A) :
 confluent (typed s (rewrite A)).
Proof.
 intros D P Q H K. destruct H as [D|D M P J H].
 - exists Q;split;auto;constructor.
 - pose proof (proj1 J) as X.
   pose proof (erase_path (@go _ _ D M P J H)) as U.
   pose proof (erase_path K) as V.
   destruct (C D P Q X U V) as [G [F [Y [Z I]]]].
   destruct (path_in T Y (proj2 (path_in T U X))) as [R G0].
   destruct (path_in T Z (proj2 (path_in T V X))) as [S F0].
   exists F. split;[|exact S]. eapply chain;[exact R|].
   apply one_step. split;auto. split;auto. left;auto.
Qed.
Theorem signature94 A (Q:Rel named) (T:declared_in A) (C:confluent_in A)
 (L:tests A Q) (X Y:named) (W:within s X) :
 theory Q X Y -> joins_at A X Y.
Proof.
 intro G. pose proof (proj2 (complete_frames L G) X Y (unchanged X Y)) as U.
 pose proof (proj1 (convert_in T U W)) as V.
 destruct (proj1 (confluence_join (confluence_in T C) X Y) V) as [Z [M N]].
 exists Z,Z. split;[exact (erase_path M)|]. split;[exact (erase_path N)|apply named_refl].
Qed.
Theorem signature92 A (Q:Rel named) (T:declared_in A) (C:confluent_in A)
 (L:tests A Q) (S:sound A Q) (X Y:named) (W:within s X) :
 theory Q X Y <-> joins_at A X Y.
Proof.
 split;[exact (signature94 T C L W)|exact (@FullRewriting.soundness93 A Q S X Y)].
Qed.
End Ranked.


(* Standard ranked symbols are the special case of a single admitted
   arity per symbol. The confluence premise concerns ranked sources. *)
Theorem fixed92 (ar:nat->nat) A (Q:Rel named)
 (T:forall D E a,A D E a -> Wiring.Good ar D /\ Wiring.Good ar E)
 (C:forall D P R,Wiring.Good ar (graph_of D) -> path (rewrite A) D P ->
   path (rewrite A) D R -> joins_at A P R)
 (L:tests A Q) (S:sound A Q) (X Y:named) (W:Wiring.Good ar X) :
 theory Q X Y <-> joins_at A X Y.
Proof.
 refine (@signature92 (fixed_signature ar) A Q _ _ L S X Y _).
 - intros D E a K. destruct (T D E a K) as [U V].
   split;intros x Z;unfold accepts,label,fixed_signature.
   + pose proof (Wiring.shape U _ Z) as F. destruct (Wiring.lbl D x);exact F.
   + pose proof (Wiring.shape V _ Z) as F. destruct (Wiring.lbl E x);exact F.
 - intros D P R H. apply C. now apply fixed_within.
 - now apply fixed_within.
Qed.

