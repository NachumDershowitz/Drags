(* Local comparison needs only uniqueness of closed classes in the
   relevant conversion components. No global normalization, confluence
   or even weak normalization of other inputs is assumed. *)
From Coq Require Import List Permutation.
Require Import Sharing Indexed ChurchRosser Sig89 Occurrence89 OccurrenceCalculus
 OccurrenceDecision FullCalculus FullRewriting OccurrencePresent OccurrencePairing
 FullSignature TestUpgradeMain RootOrbit RootViews RootCompare.
Require RootMaps.
Set Implicit Arguments.

Definition unique_closed s A :=
 forall P Q:named, within s P -> stable A P -> stable A Q ->
                    convert (rewrite A) P Q -> indexed P Q.

Lemma unique_by_confluence s A (G:declared_in s A) (C:confluent_in s A) :
 unique_closed s A.
Proof.
 intros P Q W K N H. destruct (convert_in G H W) as [V _].
 destruct (proj1 (confluence_join (confluence_in G C) P Q) V) as [Z [U T]].
 exact (named_trans (K Z (erase_path U)) (named_sym (N Z (erase_path T)))).
Qed.

Theorem local_matching s A (Q:Rel named) (C:unique_closed s A) (T:basis A Q) (S:sound A Q)
 X Y P M (L:path (rewrite A) X P) (R:path (rewrite A) Y M)
 (K:stable A P) (N:stable A M) (W:within s P) (p q:perm) X' Y'
 (B:indexed X' (num p X)) (D:indexed Y' (num q Y)) :
 theory Q X' Y' <-> indexed (num p P) (num q M).
Proof.
 assert (U:path (rewrite A) X' (num p P)).
 { eapply go;[left;exact B|exact (num_path p L)]. }
 assert (V:path (rewrite A) Y' (num q M)).
 { eapply go;[left;exact D|exact (num_path q R)]. }
 split.
 - intro Z. apply C;[exact W|apply num_stable;auto|apply num_stable;auto|].
   eapply chain;[apply conv_sym,paths_convert;exact U|].
   eapply chain;[exact (basis_conversion T Z)|now apply paths_convert].
 - intro I. apply (soundness93 S). exists (num p P),(num q M). auto.
Qed.

Theorem local_compare s A (Q:Rel named) (C:unique_closed s A) (T:basis A Q) (S:sound A Q)
 D E xs ys (d:graph_ok D) (e:graph_ok E) (L:order_of D xs) (R:order_of E ys)
 P M (U:path (rewrite A) (present d L) P) (V:path (rewrite A) (present e R) M)
 (K:stable A P) (N:stable A M) (W:within s P) :
 plain P M=true <->
 exists vs ws (l:order_of D vs) (r:order_of E ws),
   length vs=length ws /\ theory Q (present d l) (present e r).
Proof.
 rewrite (plain_spec _ (well P)).
 split.
 - intro H. destruct (proj1 (sharing_iff_present (well P) (well M)) H)
    as [ps [ms [O [B G]]]].
   destruct (both_orders (path_aligned U) O) as [vs [l [p [F I]]]].
   destruct (both_orders (path_aligned V) B) as [ws [r [q [J Z]]]].
   exists vs,ws,l,r.
   assert (A0:theory Q (present d l) (present e r)).
   { apply (proj2 (local_matching C T S U V K N W F J)).
     exact (named_trans (named_sym I) (named_trans G Z)). }
   split;[|exact A0].
   pose proof (proj1 (basis_frames T A0)) as X.
   exact (proj2 (proj2 (proj2 (present_aligned d e l r) (proj1 X)))).
 - intros [vs [ws [l [r [_ Z]]]]].
   destruct (arbitrary d L l) as [p F],(arbitrary e R r) as [q J].
   exact (RootMaps.forget_index (proj1 (local_matching C T S U V K N W F J) Z)).
Qed.
Theorem ranked_compare ar A (Q:Rel named)
 (G:declared_in (fixed_signature ar) A) (C:confluent_in (fixed_signature ar) A)
 (T:basis A Q) (S:sound A Q)
 D E xs ys (d:graph_ok D) (e:graph_ok E) (L:order_of D xs) (R:order_of E ys)
 P M (U:path (rewrite A) (present d L) P) (V:path (rewrite A) (present e R) M)
 (K:stable A P) (N:stable A M) (W:Wiring.Good ar D) :
 plain P M=true <->
 exists vs ws (l:order_of D vs) (r:order_of E ws),
   length vs=length ws /\ theory Q (present d l) (present e r).
Proof.
 apply (local_compare (unique_by_confluence G C) T S U V K N).
 refine (proj2 (path_in G U _)).
 apply fixed_within. exact (present_signature d L W).
Qed.
