(* Theorem 89 over a fixed signature. Only forks from drags in the
   signature need to be joined. A predicate on (symbol, arity) also
   permits signatures containing only a subset of the symbol codes. *)
From Coq Require Import List Arith.
Require Import Sharing ChurchRosser Indexed RootMaps Interface Frames Tests
 BoundNames Protocol CutPlan Comparisons Complete Independent Separate89
 ExplicitMaps MappedCongruence Maps89 Submission.
Set Implicit Arguments.

Definition signature := nat -> nat -> Prop.
Definition accepts (s:signature) (a:nat+nat) (k:nat) :=
 match a with inl i=>s i k | inr _=>k=0 end.
Definition within s G :=
 forall x,live G x -> accepts s (label G x) (length (args G x)).
Definition in_signature s (B:assertions) :=
 forall D E,named_basis B D E -> within s D /\ within s E.
Definition respects s (R:Rel named) :=
 forall D E,R D E -> within s D /\ within s E.
Definition ranked ar (B:assertions) :=
 forall D E,named_basis B D E -> Wiring.Good ar D /\ Wiring.Good ar E.
Definition fixed_signature (ar:nat->nat) : signature := fun f k=>k=ar f.
Lemma fixed_within ar (D:named) :
 within (fixed_signature ar) D <-> Wiring.Good ar D.
Proof.
 split.
 - intros A. constructor;[apply (once (well D))| |apply (closed_args (well D))].
   intros x X. specialize (A x X). unfold label in A. destruct (Wiring.lbl D x);exact A.
 - intros A x X. pose proof (Wiring.shape A _ X) as H.
   unfold label;destruct (Wiring.lbl D x);exact H.
Qed.
Lemma ranked_within ar B : ranked ar B -> in_signature (fixed_signature ar) B.
Proof.
 intros H D E T. rewrite !fixed_within. exact (H D E T).
Qed.

Section Signature.
Variable s:signature.

Lemma admits_renaming f D : within s D -> within s (relab f D).
Proof.
 intros A x X. specialize (A _ X).
 change (accepts s (letter f (label D x)) (length (args D x))).
 destruct (label D x);exact A.
Qed.
Lemma signature_instances R (A:in_signature s R) : respects s (instances R).
Proof.
 intros D E H. induction H.
 - apply A;auto.
 - split;apply admits_renaming;apply IHinstances.
Qed.
Lemma value_in_signature G H x y (B:bisim G H x y) :
 accepts s (label G x) (length (args G x)) <->
 accepts s (label H y) (length (args H y)).
Proof.
 destruct (bisim_step B) as [_ [_ [K J]]]. rewrite K,(Forall2_length J);reflexivity.
Qed.
Lemma indexed_signature D E (I:indexed D E) : within s D <-> within s E.
Proof.
 destruct I as [[A B] _]. split.
 - intros H y Y. destruct (B y Y) as [x T].
   apply (proj1 (value_in_signature T)),H. apply (proj1 (bisim_step T)).
 - intros H x X. destruct (A x X) as [y T].
   apply (proj2 (value_in_signature T)),H. apply (proj1 (proj2 (bisim_step T))).
Qed.
Lemma embedded_type D G i (B:copy_into D G i) x (X:live D x) :
 accepts s (label D x) (length (args D x)) <->
 accepts s (label G (i x)) (length (args G (i x))).
Proof.
 destruct (B _ X) as [K [_ Y]]. rewrite K,<-Y,length_map;reflexivity.
Qed.
Lemma beside_signature D C G (A:beside D C G) :
 within s G <-> within s D /\ within s C.
Proof.
 destruct (proj2 A) as [B K]. split.
 - intro H;split;intros x X.
   + apply (proj2 (embedded_type B _ X)),H. exact (proj1 (part_left A _ X)).
   + apply (proj2 (embedded_type K _ X)),H. exact (proj1 (part_right A _ X)).
 - intros [J L] x X. destruct (part_cases A _ X) as [Y|Y].
   + exact (proj1 (embedded_type B _ Y) (J _ Y)).
   + exact (proj1 (embedded_type K _ Y) (L _ Y)).
Qed.
Lemma output_signature G W (A:graph_ok G) (K:Wiring.valid G W) :
 within s (output G W) <-> within s G.
Proof.
 assert (S:forall x,accepts s (label (output G W) x) (length (args (output G W) x)) <->
    accepts s (label G x) (length (args G x))).
 { intro x. change (accepts s (label G x) (length (map (resolve G W) (args G x))) <-> accepts s (label G x) (length (args G x))).
   now rewrite length_map. }
 split.
 - intros T x X. destruct (W x) eqn:U.
   + destruct (Wiring.typed (proj1 K) x U) as [_ [[a Y] _]].
     change (label G x=inr a) in Y. rewrite (leaf A x X Y),Y;reflexivity.
   + apply (proj1 (S x)),T,output_live;split;auto. apply keep_iff;auto.
 - intros T x X. apply (proj2 (S x)),T. apply output_live in X;tauto.
Qed.
Lemma extension_signature D E P Q C G H W V eta (A:extension D E P Q C G H W V eta) :
 (within s P <-> within s D /\ within s C) /\
 (within s Q <-> within s E /\ within s C).
Proof.
 rewrite (out1 A),(out2 A).
 destruct (first_ok A) as [L [T [B _]]],(second_ok A) as [L' [T' [B' _]]].
 rewrite (output_signature T B),(output_signature T' B');split;apply beside_signature;auto.
Qed.
Lemma plug_signature D E P Q (A:plug D E P Q) (H:within s D <-> within s E) :
 within s P <-> within s Q.
Proof.
 destruct A as [C [G [J [W [V [eta B]]]]]].
 destruct (extension_signature B) as [I K]. tauto.
Qed.

(* Every direct application stays inside the signature in either
   direction. Restricting a conversion to these objects costs no steps. *)
Lemma step_signature rules (A:respects s rules) D E (K:named_steps rules D E) :
 within s D <-> within s E.
Proof.
 destruct K as [I|[L [R [P [Q [H [B [Y Z]]]]]]]];[apply indexed_signature;auto|].
 rewrite (indexed_signature (rename_index Y)),(indexed_signature (rename_index Z)).
 apply (plug_signature B). destruct (A L R H);tauto.
Qed.
Definition typed (r:Rel named) : Rel named :=
 fun D E=>within s D /\ within s E /\ r D E.
Lemma typed_path (r:Rel named) (A:forall D E,r D E -> (within s D <-> within s E))
 D E (K:path r D E) : within s D -> path (typed r) D E /\ within s E.
Proof.
 induction K as [D|D M E J H IH];intro Y;[split;auto;constructor|].
 pose proof (proj1 (A _ _ J) Y) as Z. destruct (IH Z) as [U W].
 split;auto. eapply go;[|exact U]. unfold typed;auto.
Qed.
Lemma signature_walk rules (A:respects s rules) D E f (K:walk rules D E f) :
 within s D -> path (typed (named_steps rules)) D E /\ within s E.
Proof.
 exact (typed_path (step_signature A) (proj1 (walk_path K))).
Qed.
Lemma signature_conversion rules (A:respects s rules) D E
 (K:convert (named_steps rules) D E) :
 within s D -> convert (typed (named_steps rules)) D E /\ within s E.
Proof.
 induction K as [D|D M E J H IH];intro Y;[split;auto;constructor|].
 assert (Z:within s M).
 { destruct J as [J|J];[apply (proj1 (step_signature A J))|apply (proj2 (step_signature A J))];auto. }
 destruct (IH Z) as [U W]. split;auto. eapply go;[|exact U].
 unfold converse_union,typed in *. tauto.
Qed.
Lemma erase_path (r:Rel named) D E (K:path (typed r) D E) : path r D E.
Proof.
 induction K;[constructor|]. eapply go;[exact (proj2 (proj2 H))|exact IHK].
Qed.

(* For the test, even an arbitrarily shared representation of a sum
   has the prescribed arities. Fresh parameters are nullary. *)
Lemma slice_signature D t p c E X (K:drawn (slice D t p c) E X) :
 within s E -> within s X.
Proof.
 intros A y Y. destruct K as [r [B _]].
 destruct (exhaustive B y Y) as [i [I [[x [H [R <-]]]|[z [Z <-]]]]].
 - destruct (inside_data B x I H R) as [_ [N V]].
   rewrite N,V,length_map. exact (A _ H).
 - destruct (outside_data B z I Z) as [_ [N [V _]]].
   rewrite N,V,length_map;reflexivity.
Qed.
Lemma forms_signature A l P (F:forms A l P)
 (H:forall p,In p l -> within s (A p)) : within s P.
Proof.
 intros y Y. destruct (proj1 (proj2 F) y Y) as [p [x [J T]]].
 apply (proj1 (value_in_signature T)). exact (H p J x (proj1 (bisim_step T))).
Qed.
Lemma test_endpoint (D E:named) t p A b P (X:within s D) (Y:within s E)
 (C:copies D E t p A) (F:forms A (CutPlan.side b (universe (sample t))) P) :
 within s P.
Proof.
 apply (forms_signature F). intros i J. apply in_map_iff in J as [c [<- K]].
 destruct b;[exact (slice_signature (proj2 (C c K)) Y)|exact (slice_signature (proj1 (C c K)) X)].
Qed.
Lemma signature_travel rules (A:respects s rules) m D E (K:travel rules m D E) :
 within s D ->
 free m D /\ free m E /\
 convert (typed (fun U V=>free m U /\ free m V /\ link rules m U V)) D E.
Proof.
 intros X. split;[exact (proj1 K)|]. split;[exact (proj1 (proj2 K))|].
 destruct K as [_ [_ H]].
 assert (I:forall U V,link rules m U V -> (within s U <-> within s V)).
 { intros U V [N|[[L [R [T W]]] _]];[exact (indexed_signature N)|].
   apply (plug_signature W). destruct (A L R T);tauto. }
 induction H as [U|U V F J H IH];[constructor|].
 assert (Y:within s V).
 { destruct J as [[_ [_ J]]|[_ [_ J]]];[apply (proj1 (I _ _ J))|apply (proj2 (I _ _ J))];auto. }
 eapply go;[|exact (IH Y)]. unfold converse_union,typed in *. tauto.
Qed.

(* A derivation between ranked endpoints can also be read using the
   restricted clauses of the congruence. Witness contexts are ranked
   since each of their internal vertices survives the product. *)
Definition typed_plug (D E P Q:named) :=
 within s D /\ within s E /\ within s P /\ within s Q /\ plug D E P Q.
Definition typed_generated (eqns:Rel named) :=
 cong (typed renaming) (typed indexed) typed_plug (typed eqns).
Lemma generated_signature eqns (A:respects s eqns) D E (K:generated eqns D E) :
 (within s D <-> within s E) /\ (within s D -> typed_generated eqns D E).
Proof.
 induction K as [D E H|D E H|D E H|D|D E G [K B]|D E F G [J B] H [K L]|
                 D E P Q G [J L] H].
 - destruct (A D E H). split;[tauto|]. intro. apply gen;unfold typed;auto.
 - pose proof (indexed_signature H). split;auto. intro. apply repr;unfold typed;tauto.
 - pose proof (indexed_signature (rename_index H)). split;auto. intro. apply rename;unfold typed;tauto.
 - split;[tauto|]. intros;apply refl.
 - split;[tauto|]. intros. apply sym,B;tauto.
 - split;[tauto|]. intro. eapply trans;[apply B|apply L];tauto.
 - pose proof (plug_signature H J) as T. split;auto. intro Y.
   assert (D0:within s D).
   { destruct H as [C [S [S' [W [V [eta B]]]]]].
     destruct (extension_signature B);tauto. }
   eapply context;[exact (L D0)|]. unfold typed_plug;tauto.
Qed.
Lemma erase_generated eqns D E (K:typed_generated eqns D E) : generated eqns D E.
Proof.
 induction K.
 - apply gen;exact (proj2 (proj2 H)).
 - apply repr;exact (proj2 (proj2 H)).
 - apply rename;exact (proj2 (proj2 H)).
 - apply refl.
 - apply sym;auto.
 - eapply trans;eauto.
 - eapply context;[exact IHK|]. apply H.
Qed.

(* Only confluence within the signature is required. *)
Definition signature_confluence (rules:Rel named) :=
 forall (D P Q:named) alpha beta,within s D -> walk rules D P alpha -> walk rules D Q beta ->
 map_join rules P Q (fun x=>beta (inverse D alpha x)).
Lemma typed_confluence rules (A:respects s rules) (C:signature_confluence rules) :
 confluent (typed (named_steps rules)).
Proof.
 intros D P Q H K.
 destruct H as [D|D M P T H].
 - exists Q. split;[exact K|constructor].
 - pose proof (proj1 T) as X.
   destruct (path_map (erase_path (@go _ _ D M P T H))) as [a W],
            (path_map (erase_path K)) as [b V].
   pose proof (root_compose (root_inverse (proj2 (walk_path W))) (proj2 (walk_path V))) as F.
   destruct (proj2 (join_iff rules F) (C D P Q a b X W V)) as [U [Z [Y [J L]]]].
   pose proof (proj2 (signature_walk A W X)) as D1.
   pose proof (proj2 (signature_walk A V X)) as D2.
   destruct (typed_path (step_signature A) Y D1) as [R G].
   destruct (typed_path (step_signature A) J D2) as [S B].
   exists Z. split;[|exact S]. eapply chain;[exact R|].
   apply one_step;split;auto. split;auto. left;auto.
Qed.
Theorem signature91 (B R:assertions)
 (A:in_signature s R) (C:signature_confluence (instances R)) (T:equation_test B R)
 (D E:named) eta (X:within s D) (K:mapped_generated (named_basis B) D E eta) :
 map_join (instances R) D E eta.
Proof.
 destruct (generated_forget K) as [G F].
 pose proof (signature_instances A) as Z.
 pose proof (completeness_conversion (@closed_variants R) (presented T) G) as V.
 pose proof (proj1 (signature_conversion Z V X)) as W.
 destruct (proj1 (confluence_join (typed_confluence Z C) D E) W) as [P [Y Y']].
 apply (proj1 (join_iff (instances R) F)).
 exists P,P. split;[exact (erase_path Y)|]. split;[exact (erase_path Y')|apply named_refl].
Qed.
Theorem signature89 (B R:assertions)
 (A:in_signature s R) (C:signature_confluence (instances R)) (T:equation_test B R)
 (S:sound_variants B R) (D E:named) eta (M:fibre_map D E eta) (X:within s D) :
 mapped_generated (named_basis B) D (carry D E M) eta <->
 map_join (instances R) D (carry D E M) eta.
Proof.
 split;[apply signature91;auto|]. intros H.
 pose proof (proj2 (@carry_join (instances R) D E eta M) H) as J.
 assert (H0:forall l r,instances R l r -> generated (named_basis B) l r).
 { intros l r K. destruct (@S l r K) as [f G]. exact (proj1 (generated_forget G)). }
 apply (proj2 (generated_iff (presented_maps (@closed_variants R) (presented T)) _ _ _)).
 split;[exact (@soundness90 _ _ H0 D (carry D E M) J)|apply carry_map].
Qed.
End Signature.

Definition fixed_confluence ar (rules:Rel named) :=
 forall (D P Q:named) alpha beta, Wiring.Good ar D -> walk rules D P alpha -> walk rules D Q beta ->
 map_join rules P Q (fun x=>beta (inverse D alpha x)).
Theorem fixed89 ar (B R:assertions) :
 ranked ar B -> ranked ar R -> fixed_confluence ar (instances R) ->
 equation_test B R -> sound_variants B R ->
 forall (D E:named) eta (M:fibre_map D E eta),
 Wiring.Good ar D -> Wiring.Good ar E ->
 (mapped_generated (named_basis B) D (carry D E M) eta <->
  map_join (instances R) D (carry D E M) eta).
Proof.
 intros _ A C T S D E eta M X _.
 refine (@signature89 (fixed_signature ar) B R (ranked_within A) _ T S D E eta M _).
 - intros U P Q a b H. exact (C U P Q a b (proj1 (fixed_within _ _) H)).
 - apply fixed_within;auto.
Qed.
