(* General-diagram obstruction. No graph cycle until the last step:
   a cyclic value representation forces walks of unbounded length. *)
From Coq Require Import List Arith Lia.
Require Import Sharing Category PushoutPaths CategoryPlusColimit.
Import ListNotations.
Set Implicit Arguments.

Definition class_cycle T x :=
 exists t d n,walk T x d t /\ walk T t (S n) t.
Lemma splicing T x t u d n (W:walk T x d t) (R:walk T t n u) :
  walk T x (d+n) u.
Proof.
 induction R;[rewrite Nat.add_0_r;auto|].
 rewrite Nat.add_succ_r;econstructor;eauto.
Qed.
Lemma every_length T x (C:class_cycle T x) n : exists y, walk T x n y.
Proof.
 destruct C as [t [d [k [R E]]]].
 assert (B:exists m,n<=m /\ walk T x m t).
 { induction n as [|n [m [L W]]].
   - exists d;split;auto;lia.
   - exists (m+S k);split;[lia|eapply splicing;eauto]. }
 destruct B as [m [L W]];exact (prefix W L).
Qed.
(* A class graph need only be simulated. The witness may assign
   several representatives to a class rather than a chosen one. *)
Definition paths_into T G (R:relation) :=
 forall u x,R u x->live G x /\
  forall v, In v (args T u) -> exists y, In y (args G x) /\ R v y.
Lemma follow T G (R:relation) (L:paths_into T G R) u x n v
   (C:R u x) (W:walk T u n v) :
  exists y,walk G x n y /\ R v y.
Proof.
 induction W as [U|k y z W [s [B M]] Z].
 - exists x;split;[apply stay;exact (proj1 (L _ _ C))|auto].
 - destruct (proj2 (L _ _ M) z Z) as [t [E D]].
   exists t;split;[eapply along;eauto|auto].
Qed.
Lemma paired_member (R:relation) l k (E:Forall2 R l k) u (U:In u l) :
 exists v, In v k /\ R u v.
Proof.
 induction E;[contradiction|]. destruct U as [<-|U].
 - exists y;split;[left|];auto.
 - destruct (IHE U) as [v [V Q]];exists v;split;[right|];auto.
Qed.
Definition representatives T G (r:nat->nat) :=
  forall u v, In v (args T u) ->
   exists w,In w (args G (r u)) /\ bisim G G (r v) w.
Lemma representative_paths T G r (C:representatives T G r) :
 paths_into T G (fun u x=>bisim G G (r u) x).
Proof.
 intros u x B. destruct (bisim_step B) as [_ [X [_ W]]].
 split;[auto|]. intros v E. destruct (C u v E) as [w [V Q]].
 destruct (paired_member W _ V) as [y [Y B']].
 exists y;split;[auto|eapply bisim_trans;eauto].
Qed.
Section GeneralDiagram.
Variable ar:nat->nat.
Variable J:list nat.
Variable A:nat->graph.
Variable D:nat->nat->cmap->Prop.
Hypothesis good : forall i,In i J->object ar (A i).
Variable i x:nat.
Hypothesis i_in:In i J.
Hypothesis x_in:live (A i) x.
Definition separated H g :=
 cone ar J A D H g /\
 (forall j y, In j J -> internal (A j) y ->cv (g j) y<>cv (g i) x).
Lemma lift_cone H g (S:separated H g) n :
  cone ar J A D (lifted H (cv (g i) x) n)
       (fun j=>comp (embed H (cv (g i) x)) (g j)).
Proof.
 destruct S as [[O [F C]] X].
 split;[exact (lifted_obj _ _ O)|]. split.
 - intros j L. apply lift_arm;[exact (proj1 O)|exact (proj1 (good j L))|apply F;auto|].
   intros y Y;apply X;auto.
 - intros j k a U V M Z;destruct (C j k a U V M Z) as [B T].
   split.
   + intros y Y;exact (f_equal (at_level 0) (B y Y)).
   + intros p P;exact (f_equal (liftpin H (cv (g i) x)) (T p P)).
Qed.
Theorem diagram_walk_bound H g (S:separated H g) P f (W:weak ar J A D P f)
 n v (U:walk P (cv (f i) x) n v) :
 Datatypes.S n <= length (verts P).
Proof.
 destruct (proj2 W _ _ (lift_cone S n)) as [h [M C]].
 eapply layered_bound;[exact (proj1 (proj1 (proj1 W)))|exact M| |exact U].
 exact (proj1 (C _ i_in) x x_in).
Qed.

Theorem diagram_cycle_obstruction H g (S:separated H g)
 T t (X:class_cycle T t)
 (Layers:forall P f, cone ar J A D P f ->
  exists R,paths_into T P R /\ R t (cv (f i) x)) :
 ~ exists P f,weak ar J A D P f.
Proof.
 intros [P [f W]]. destruct (Layers P f (proj1 W)) as [R [Y B]].
 destruct (every_length X (length (verts P))) as [v U].
 destruct (follow Y (cv (f i) x) B U) as [z [V _]].
 pose proof (diagram_walk_bound S W V);lia.
Qed.
Theorem diagram_representative_obstruction H g (S:separated H g)
 T t (X:class_cycle T t)
 (Layers:forall P f, cone ar J A D P f ->
  exists r, representatives T P r /\ bisim P P (r t) (cv (f i) x)) :
 ~ exists P f,weak ar J A D P f.
Proof.
 apply (diagram_cycle_obstruction S X).
 intros P f C;destruct (Layers P f C) as [r [W B]].
 exists (fun u y=>bisim P P (r u) y);split;[apply representative_paths;auto|exact B].
Qed.
End GeneralDiagram.
