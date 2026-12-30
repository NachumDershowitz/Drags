Require Import TestUpgradeMain.
(* Root names are bookkeeping. In particular, the injective numbering
   of the result can be changed on a physical witness, through a sum,
   under an alpha-conversion, or after a port reconnection. *)
From Coq Require Import List Arith Bool Lia Permutation.
Require Import Sharing Indexed ChurchRosser Frames Draw Reattach Protocol BoundNames
  OccurrenceNumbers OccurrenceCalculus OccurrenceDecision Occurrence89 FullCalculus FullRewriting
  OccurrencePresent OccurrencePairing OccurrenceStages.
Require RootMaps.
Import ListNotations.
Set Implicit Arguments.

Section Renumber.
Context {f:nat->nat} (I:injection f).

Lemma resupply r (D:named) zs l (B:budget r D zs) (M:domain_of l r) :
 budget (@output_plan f l r) D zs.
Proof.
 intros x X. destruct (B x X) as [k [R E]]. exists k. split;[|exact E].
 destruct R as [[K N]|[u U]].
 - left. split;auto. intros n j J. exact (N _ _ (proj1 (register_backward l r n J))).
 - right. exists (f u). exact (register_forward I M u U).
Qed.

Lemma supply_names r (D X:named) (U:drawn r D X) :
 domain_of (all_numbers X) r.
Proof.
 destruct U as [c [H _]]. intros n a k K.
 destruct (root_in H n K) as [_ [[V _] [N _]]].
 unfold all_numbers. rewrite <- N. apply in_map. exact V.
Qed.

Lemma numbered_provides D P : provides D P -> provides (number I D) (number I P).
Proof.
 intros [U V]. split;[exact U|]. intros x X.
 destruct (V x X) as [y [Y B]]. exists y. split;[now apply number_mates|exact B].
Qed.
Lemma numbered_sum D K P :
 together D K P -> together (number I D) (number I K) (number I P).
Proof.
 intros [V [W [Y F]]]. split;[apply numbered_provides;auto|].
 split;[apply numbered_provides;auto|]. split;[exact Y|].
 intros y A. destruct (F y A) as [[x X]|[x X]];[left|right];exists x;now apply number_mates.
Qed.

Lemma stage_number A m L R D E :
 stages A false m L R D E -> stages A false m L R (number I D) (number I E).
Proof.
 induction 1 as [m L R X Y B0
  |m L R X Y K P Q Z IH G T B C
  |m n L R X Y h Z IH J V W
  |L R X Y P Q r zs Z IH C F T B H J].
 - apply physical. destruct B0 as
   [m L R C G H B V a b use TL TR O N d l e u p s q t g j K M W|X Y N];[|discriminate].
   exact (@apply_board A false m L R C G H B V a b use TL TR O N d l e u p s q t g
     (fun x=>f (j x)) K (fun x y H=>M x y (I H)) W).
 - eapply (beside (K:=number I K)); [exact IH|exact G| |exact (numbered_sum B)|exact (numbered_sum C)].
   intros x y U V H. exact (T _ _ U V (I H)).
 - exact (variables n h IH J V W).
 - pose proof (supply_names H) as M.
   eapply (@ports A false L R X Y _ _ (@output_plan f (all_numbers P) r) zs).
   + exact Z.
   + exact C.
   + exact F.
   + exact T.
   + exact (resupply B M).
   + exact (output_draw I H M).
   + exact (output_draw I J M).
Qed.
End Renumber.

Record perm := Perm {
 fn :> nat->nat; undo:nat->nat;
 back : forall x,undo (fn x)=x;
 forth : forall x,fn (undo x)=x
}.
Definition inject (p:perm) : injection p :=
 fun i j E=>eq_trans (eq_sym (back p i)) (eq_trans (f_equal (undo p) E) (back p j)).
Definition inv (p:perm) := @Perm (undo p) p (forth p) (back p).
Definition num p := number (inject p).
Lemma num_rename p X Y : renaming X Y -> renaming (num p X) (num p Y).
Proof.
 intros [h [B E]]. exists h. split;[exact B|].
 intros x H. exact (f_equal (fn p) (E x H)).
Qed.
Lemma num_inv p X : indexed X (num (inv p) (num p X)).
Proof.
 apply rename_index. exists (fun x=>x). split.
 - split;[rewrite map_id;reflexivity|]. intros x K. rewrite map_id. auto.
 - intros x K. symmetry. exact (back p (name X x)).
Qed.
Lemma num_step A p X Y : rewrite A X Y -> rewrite A (num p X) (num p Y).
Proof.
 intros [B|[L [R [D [E [V [[m J] [T W]]]]]]]].
 - left. now apply number_indexed.
 - right. exists L,R,(num p D),(num p E). split;auto. split.
   + exists m. exact (stage_number (inject p) J).
   + split;now apply num_rename.
Qed.
Lemma num_path A p X Y : path (rewrite A) X Y -> path (rewrite A) (num p X) (num p Y).
Proof. induction 1;[constructor|eapply go;[apply num_step;exact H|exact IHpath]]. Qed.
Definition stable A := class_closed (acting A) (instance A).
Lemma num_stable A p X : stable A X -> stable A (num p X).
Proof.
 intros C Y K. pose proof (num_path (inv p) K) as T.
 pose proof (C _ (@go _ (rewrite A) X _ _ (or_introl (num_inv p X)) T)) as M.
 apply (proj1 (number_indexed (inject (inv p)) _ _)).
 exact (named_trans (named_sym (num_inv p X)) M).
Qed.
Lemma path_aligned A X Y : path (rewrite A) X Y -> aligned X Y.
Proof.
 induction 1 as [X|X Y Z S U V];[exact (proj1 (proj2 (named_refl X)))|].
 eapply align_trans;[|exact V]. destruct S as [B|[L [R [D [E [_ [[m J] [T W]]]]]]]].
 - exact (proj1 (proj2 B)).
 - eapply align_trans;[exact (proj1 (proj2 (rename_index T)))|].
   eapply align_trans;[exact (proj1 (stage_description J))|].
   exact (proj1 (proj2 (named_sym (rename_index W)))).
Qed.

Theorem all_bijections A (Q:Rel named) (C:confluent_at A) (T:basis A Q) (S:sound A Q)
 X Y P M (L:path (rewrite A) X P) (R:path (rewrite A) Y M)
 (K:stable A P) (N:stable A M) (p q:perm) X' Y'
 (B:indexed X' (num p X)) (D:indexed Y' (num q Y)) :
 theory Q X' Y' <-> indexed (num p P) (num q M).
Proof.
 rewrite (total_theorem92 C T S).
 apply (compare_closed C (@go _ (rewrite A) _ _ _ (or_introl B) (num_path p L))
                         (@go _ (rewrite A) _ _ _ (or_introl D) (num_path q R))
                         (@num_stable A p P K) (@num_stable A q M N)).
Qed.
