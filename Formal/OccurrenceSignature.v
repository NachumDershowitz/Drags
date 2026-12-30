(* The restricted confluence premise for occurrence rules.
   Signature membership is reflected as well as preserved. Thus
   an undirected conversion can be checked inside one signature. *)
From Coq Require Import List Arith Bool.
Require Import Sharing ChurchRosser Indexed Interface Frames BoundNames Protocol
 Sig89 OccurrencePairing OccurrencePresent BlockStage Occurrence89
 OccurrenceCalculus OccurrenceMain.
Set Implicit Arguments.

Section Ranked.
Variable s:signature.
Definition declared_in (A:family) :=
 forall D E a,A D E a -> within s D /\ within s E.
Definition confluent_in (A:family) :=
 forall X P Q,within s (graph_of X) -> path (rewrite A) X P ->
 path (rewrite A) X Q -> joins_at A P Q.

Lemma sees G H (R:forall x,live G x -> exists y,bisim G H x y) :
 within s H -> within s G.
Proof.
 intros K x X. destruct (R x X) as [y T].
 apply (proj2 (value_in_signature s T)),K. apply (proj1 (proj2 (bisim_step T))).
Qed.
Lemma code_in D xs (d:graph_ok D) (l:order_of D xs) f (I:injection f) :
 within s (code d l I) <-> within s D.
Proof.
 destruct (present_values d l) as [X Y]. split;[|apply (sees X)].
 apply sees. intros x H. destruct (Y x H) as [y T]. exists y;apply bisim_sym;exact T.
Qed.
Lemma renaming_in f (D:named) : within s (relnamed f D) <-> within s D.
Proof.
 split;[|exact (@admits_renaming s f D)].
 intros A x X. specialize (A _ X).
 change (accepts s (letter f (label D x)) (length (args D x))) in A.
 destruct (label D x);exact A.
Qed.
Lemma rules_in A (T:declared_in A) : respects s (instance A).
Proof.
 intros X Y K. induction K.
 - rewrite !code_in;exact (T _ _ _ O).
 - rewrite !renaming_in;auto.
Qed.
Lemma sum_in D E P (M:together D E P) : within s P <-> within s D /\ within s E.
Proof.
 destruct M as [[U _] [[V _] [W _]]].
 split;[intro H;split;[exact (sees U H)|exact (sees V H)]|].
 intros [K L] y Y. destruct (W y Y) as [[x H]|[x H]].
 - apply (proj1 (value_in_signature s H)),K;exact (proj1 (bisim_step H)).
 - apply (proj1 (value_in_signature s H)),L;exact (proj1 (bisim_step H)).
Qed.
Definition outside_in f :=
 forall i z, i<count f -> outside f i z -> accepts s (mark f i z) (length (successors f i z)).
Lemma frame_in f D P (M:drawn f D P) : within s P <-> within s D /\ outside_in f.
Proof.
 destruct M as [c [A _]]. split.
 - intro U. split.
   + intros x X. destruct (label D x) as [b|a] eqn:T.
     * assert (K:retained f (label D x)=true) by (rewrite T;auto).
       destruct (inside_data A x (nonempty f) X K) as [Y [N V]].
       specialize (U _ Y). rewrite N,V,length_map,T in U;exact U.
     * rewrite (leaf (well D) _ X T);reflexivity.
   + intros i z I Z. destruct (outside_data A z I Z) as [Y [N [V _]]].
     specialize (U _ Y). rewrite N,V,length_map in U;exact U.
 - intros [H L] y Y. destruct (exhaustive A y Y) as [i [I [[x [X [K <-]]]|[z [Z <-]]]]].
   + destruct (inside_data A x I X K) as [_ [N V]]. rewrite N,V,length_map;apply H;auto.
   + destruct (outside_data A z I Z) as [_ [N [V _]]]. rewrite N,V,length_map;apply L;auto.
Qed.


Lemma stage_in A t m L R D E (T:stages A t m L R D E) :
 (within s L <-> within s R) -> (within s D <-> within s E).
Proof.
 induction T as [m L R X Y B0
  |m L R X Y K P Q Z IH _ _ B C
  |m n L R X Y f Z IH _ _ _
  |L R X Y P Q f zs Z IH _ _ _ _ B C].
 - destruct B0 as [m L R C G H B V a b use O N d l e u p h q k f g I J W|X Y F U];[|auto].
   destruct (left_board O) as [B1 [A1 [T1 _]]],(right_board O) as [B2 [A2 [T2 _]]].
   rewrite !code_in,(output_signature s A1 T1),(output_signature s A2 T2),
     (beside_signature s B1),(beside_signature s B2). tauto.
 - rewrite (sum_in B),(sum_in C);tauto.
 - now rewrite !renaming_in.
 - rewrite (frame_in B),(frame_in C);tauto.
Qed.
Lemma rewrite_in A (T:declared_in A) D E (K:rewrite A D E) : within s D <-> within s E.
Proof.
 destruct K as [I|[L [R [P [Q [U [[m B] [Y Z]]]]]]]];[exact (indexed_signature s I)|].
 rewrite (indexed_signature s (rename_index Y)),(indexed_signature s (rename_index Z)).
 apply (stage_in B). destruct (rules_in T U);tauto.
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
Theorem signature91 A (Q:Rel named) (T:declared_in A) (C:confluent_in A)
 (L:tests A Q) (X Y:named) (W:within s X) :
 theory Q X Y -> joins_at A X Y.
Proof.
 intro G. pose proof (proj2 (complete_frames L G) X Y (unchanged X Y)) as U.
 pose proof (proj1 (convert_in T U W)) as V.
 destruct (proj1 (confluence_join (confluence_in T C) X Y) V) as [Z [M N]].
 exists Z,Z. split;[exact (erase_path M)|]. split;[exact (erase_path N)|apply named_refl].
Qed.
Theorem signature89 A (Q:Rel named) (T:declared_in A) (C:confluent_in A)
 (L:tests A Q) (S:sound A Q) (X Y:named) (W:within s X) :
 theory Q X Y <-> joins_at A X Y.
Proof.
 split;[exact (signature91 T C L W)|exact (@OccurrenceMain.soundness90 A Q S X Y)].
Qed.
End Ranked.


(* Standard ranked symbols are the special case of a single admitted
   arity per symbol. The confluence premise concerns ranked sources. *)
Theorem fixed89 (ar:nat->nat) A (Q:Rel named)
 (T:forall D E a,A D E a -> Wiring.Good ar D /\ Wiring.Good ar E)
 (C:forall D P R,Wiring.Good ar (graph_of D) -> path (rewrite A) D P ->
   path (rewrite A) D R -> joins_at A P R)
 (L:tests A Q) (S:sound A Q) (X Y:named) (W:Wiring.Good ar X) :
 theory Q X Y <-> joins_at A X Y.
Proof.
 refine (@signature89 (fixed_signature ar) A Q _ _ L S X Y _).
 - intros D E a K. destruct (T D E a K) as [U V].
   split;intros x Z;unfold accepts,label,fixed_signature.
   + pose proof (Wiring.shape U _ Z) as F. destruct (Wiring.lbl D x);exact F.
   + pose proof (Wiring.shape V _ Z) as F. destruct (Wiring.lbl E x);exact F.
 - intros D P R H. apply C. now apply fixed_within.
 - now apply fixed_within.
Qed.

