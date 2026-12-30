(* Comparing two finite drags after the chosen root map has been recorded
   in their names. The bisimulation table includes rootless components. *)
From Coq Require Import List Arith Bool Lia.
Require Import Sharing Indexed.
Import ListNotations.
Set Implicit Arguments.

Definition coversb (D E:named) (b:nat -> nat -> bool) :=
 forallb (fun x =>
   existsb (fun y =>
     b x y && ((roots D x =? 0) ||
                ((name D x =? name E y) && (roots D x =? roots E y))))
     (verts E))
   (verts D).

Definition covers_index (D E:named) :=
 forall x, live D x -> exists y,
    bisim D E x y /\ (rooted D x -> mates D E x y).

Lemma coversb_spec (D E:named) b
 (B:forall x y, b x y = true <-> bisim D E x y) :
 coversb D E b = true <-> covers_index D E.
Proof.
 unfold coversb, covers_index. rewrite forallb_forall. split.
 - intros H x X. specialize (H x X). apply existsb_exists in H.
   destruct H as (y&Y&K).
   rewrite andb_true_iff,B,orb_true_iff,andb_true_iff,!Nat.eqb_eq in K.
   destruct K as [A L]. exists y. split; [exact A|].
   intros R. split; [exact R|]. destruct R as [_ P]. destruct L as [Z|[N W]].
   + lia.
   + split; [split; [exact Y|lia]|auto].
 - intros H x X. destruct (H x X) as (y&A&K). apply existsb_exists.
   exists y. split; [exact (proj1 (proj2 (bisim_step A)))|].
   rewrite andb_true_iff,B,orb_true_iff,andb_true_iff,!Nat.eqb_eq.
   split; [exact A|]. destruct (Nat.eq_dec (roots D x) 0) as [Z|P]; [auto|].
   right. assert (R:rooted D x) by (split; [exact X|lia]). exact (proj2 (proj2 (K R))).
Qed.

Lemma covers_index_spec (D E:named) :
 covers_index D E /\ covers_index E D <-> indexed D E.
Proof.
 split.
 - intros [A B]. split.
   + split.
     * intros x X. destruct (A x X) as (y&H&_). eauto.
     * intros y Y. destruct (B y Y) as (x&H&_). eauto using bisim_sym.
   + split.
     * split.
       -- intros x X. destruct (A x (proj1 X)) as (y&_&H). eauto.
       -- intros y Y. destruct (B y (proj1 Y)) as (x&_&H). eauto using mate_rev.
     * intros x y M. destruct (A x (proj1 (proj1 M))) as (z&Z&K).
       rewrite (mate_unique M (K (proj1 M))). exact Z.
 - intros [[F G] [[A B] C]]. split.
   + intros x X. destruct (Nat.eq_dec (roots D x) 0) as [Z|P].
     * destruct (F x X) as [y Y]. exists y. split; [exact Y|]. intros [_ H]. lia.
     * assert (R:rooted D x) by (split; [exact X|lia]). destruct (A x R) as [y Y].
       exists y. split; [exact (C x y Y)|auto].
   + intros y Y. destruct (Nat.eq_dec (roots E y) 0) as [Z|P].
     * destruct (G y Y) as [x X]. exists x. split; [exact (bisim_sym X)|].
       intros [_ H]. lia.
     * assert (R:rooted E y) by (split; [exact Y|lia]). destruct (B y R) as [x X].
       exists x. split; [exact (bisim_sym (C x y X))|auto using mate_rev].
Qed.

Definition indexedb (D E:named) : bool :=
 let b := compare_vertices D E in
 coversb D E b && coversb E D (fun y x => b x y).

Theorem indexedb_spec (D E:named) :
 indexedb D E = true <-> indexed D E.
Proof.
 unfold indexedb. rewrite andb_true_iff, <- covers_index_spec.
 assert (T:forall y x, compare_vertices D E x y = true <-> bisim E D y x).
 { intros y x. rewrite compare_spec. split; apply bisim_sym. }
 rewrite (coversb_spec D E (compare_vertices D E) (compare_spec D E)).
 rewrite (coversb_spec E D (fun y x=>compare_vertices D E x y) T). reflexivity.
Qed.
