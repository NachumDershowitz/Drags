(* Section 7.4 on explicitly numbered individual roots.
   The primitive relation checks the actual boards on the two rule
   operands. The choice of physical rule is made before projecting it
   to a presentation, even if two presentations have the same values.
   The three staging constructors retain witnesses for sum, freshening
   and reconnection. No frame existence or lifting premise is included
   in the primitive constructor. *)
From Coq Require Import List Arith Bool Lia.
Require Import Sharing ChurchRosser Indexed Interface Frames Draw Stack BoundNames
 Protocol Reattach NamedWeakening OccurrenceStages OccurrenceFace OccurrenceRelabel
 OccurrencePresent OccurrencePairing BlockStage OrderBridge OccurrenceNumbers
 OccurrenceInner Occurrence89.
Set Implicit Arguments.

Definition family := graph -> graph -> pairs -> Prop.
Definition everything : family := fun _ _ _=>True.
Definition injection (f:nat->nat) := forall i j,f i=f j -> i=j.
Definition protected (m:nat->bool) P Q :=
 forall x,m x=true -> toll P x=toll Q x.
Definition code D xs (d:graph_ok D) (l:order_of D xs) f (I:injection f) :=
 number I (OccurrencePresent.present d l).
Arguments code {D xs} d l {f} I.

Inductive instance (R:family) : Rel named :=
| declared L U a (O:R L U a)
 (d:graph_ok L) (l:order_of L (map fst a))
 (e:graph_ok U) (u:order_of U (map snd a))
 f (I:injection f) : instance R (code d l I) (code e u I)
| renamed X Y f (I:injection f) :
 instance R X Y -> instance R (relnamed f X) (relnamed f Y).
Theorem instance_variants R : variants (instance R).
Proof. intros L U f A J. now apply renamed. Qed.

Definition inactive : nat->bool := fun _=>false.
Inductive atom (A:family) (empty_allowed:bool) : Occurrence89.operation :=
 | apply_board m L R C G H B V a b
   (use:A L R a)
   (O:BlockStage.operation L R C G H B V a) (N:BlockStage.residual C G H B V a b)
   (d:graph_ok L) (l:order_of L (map fst a))
   (e:graph_ok R) (u:order_of R (map snd a))
   (p:graph_ok (output G B)) (s:order_of (output G B) (map fst b))
   (q:graph_ok (output H V)) (t:order_of (output H V) (map snd b))
   f g (I:injection f) (J:injection g) :
   protected m (output G B) (output H V) ->
   atom A empty_allowed m (code d l I) (code e u I) (code p s J) (code q t J)
 | idle X Y : empty_allowed=true -> aligned X Y -> atom A empty_allowed inactive X Y X Y.

Lemma atom_description A t m L R D E (S:atom A t m L R D E) :
 aligned D E /\ (face L R -> inner_plan L R D E).
Proof.
 destruct S as [m L R C G H B V a b Use O N d l e u p s q t' f g I J M|X Y T U].
 - unfold code. split.
   + apply number_aligned,present_aligned,pair_orders;auto. exact (identified N).
   + intro F. apply number_face in F. apply (renumber_output J).
     apply (renumber_input I). exact (@physical_inner L R C G H B V a b O N d l e u p s q t' F).
 - split;auto. intro F. exists (identity_plan X). split;[apply identity_support|].
   split;apply unit_family;[reflexivity|apply identity_drawing,face_self|reflexivity|apply identity_drawing;exact F].
Qed.

Lemma plan_interface L R D E : face L R -> inner_plan L R D E -> face D E.
Proof.
 intros F [f [S [A B]]].
 destruct (A _ (nonempty f)) as [X [U I]],(B _ (nonempty f)) as [Y [V J]].
 exact (face_chain (share_face I) (face_chain (frame_interface F U V) (face_rev (share_face J)))).
Qed.
Section Witnesses.
Variable spec:family.
Variable allow:bool.
Let seed:=atom spec allow.
Inductive stages : operation :=
 | physical m L R D E : seed m L R D E ->
      stages m L R D E
 | beside m L R D E K P Q :
      stages m L R D E -> free m K -> distinct_roots D K ->
      together D K P -> together E K Q -> stages m L R P Q
 | variables (m n:nat->bool) L R D E (f:nat->nat) :
      stages m L R D E -> (forall a b,f a=f b -> a=b) ->
      (forall a,m a=true -> f a=a) -> (forall a,m a=false -> n (f a)=false) ->
      stages n (relnamed f L) (relnamed f R) (relnamed f D) (relnamed f E)
 | ports L R D E P Q f zs :
      stages (remove_label f) L R D E -> cuttable f zs ->
      free (remove_label f) D -> free (remove_label f) E ->
      budget f D zs -> drawn f D P -> drawn f E Q ->
      stages (fun _=>false) L R P Q.

Theorem stage_description m L R D E (S:stages m L R D E) :
 aligned D E /\ (face L R -> inner_plan L R D E).
Proof.
 induction S as [m L R D E H
   |m L R D E K X Y H [I J] Z U B T
   |m n L R D E f H [I J] N U V
   |L R D E X Y f zs H [I J] T _ _ U B C].
 - exact (atom_description H).
 - destruct (sum_witness I U B T) as [P [Q [W [G F]]]].
   split.
   + destruct W as [Cx [A [A' [B1 [B2 [eta Ex]]]]]].
     exact (align_trans (proj1 (proj2 G))
       (align_trans (Indexed.residual Ex) (proj1 (proj2 (named_sym F))))).
   + intros M. eapply shift_outputs;[|exact G|exact F].
     exact (OccurrenceStages.combine M (J M) (old_plan (plan_interface M (J M)) W)).
 - split;[exact I|]. intros Y. apply (rename_inner f N). apply J.
   eapply reflect_face; eauto.
 - split;[exact (drawn_aligned B C)|]. intros M.
   exact (OccurrenceStages.combine M (J M) (port_plan T U B C)).
Qed.
Theorem stages_local : local_laws stages.
Proof.
 constructor.
 - intros. exact (proj1 (stage_description H)).
 - intros L R D E F [m A]. pose proof (proj2 (stage_description A) F) as T.
   split;[exact (plan_interface F T)|exact T].
 - intros rules V m D E K P Q [L [R [A B]]] F U G H.
   exists L,R. split;auto. exact (beside B F U G H).
 - intros rules V m n f I U Z D E [L [R [A B]]].
   exists (relnamed f L),(relnamed f R). split;[apply V;auto|].
   exact (variables n f B I U Z).
 - intros rules V f zs D E P Q T F G [L [R [A B]]] U H K.
   exists (fun _=>false),L,R. split;[auto|exact (ports B T F G U H K)].
Qed.

End Witnesses.
