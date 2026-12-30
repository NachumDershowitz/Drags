(* A vertex presentation for individually named root occurrences.
   Each root gets one fresh copy of its owner, with edges to the old
   successors, and all old vertices remain, now rootless. This is used
   for comparisons modulo sharing, not for changing direct matches. *)
From Coq Require Import List Arith Lia Permutation.
Require Import Sharing Indexed Interface OccurrencePairing.
Set Implicit Arguments.

Definition unit_offset D := S (fold_right Nat.max 0 (verts D)).
Definition unit_copy D n := unit_offset D+n.
Definition unit_name D x := x-unit_offset D.
Definition project D (xs:list nat) x :=
 if x <? unit_offset D then x else nth (unit_name D x) xs 0.
Definition expand D xs : graph := Graph
 (verts D++seq (unit_offset D) (length xs))
 (fun x=>label D (project D xs x))
 (fun x=>args D (project D xs x))
 (fun x=>if x <? unit_offset D then 0 else 1).

Lemma old_small D x (X:live D x) : x<unit_offset D.
Proof.
 unfold unit_offset. unfold live in X. induction (verts D) as [|z l IH];
 [contradiction|]. simpl. destruct X as [->|Y];[lia|]. specialize (IH Y);lia.
Qed.
Lemma old_project D xs x (X:live D x) : project D xs x=x.
Proof. unfold project;now rewrite (proj2 (Nat.ltb_lt _ _) (old_small D x X)). Qed.
Lemma old_live D xs x (X:live D x) : live (expand D xs) x.
Proof. apply in_or_app;now left. Qed.
Lemma copy_name D n : unit_name D (unit_copy D n)=n.
Proof. unfold unit_name,unit_copy;lia. Qed.
Lemma copy_project D xs n :
 project D xs (unit_copy D n)=nth n xs 0.
Proof.
 unfold project. rewrite copy_name. destruct (Nat.ltb_spec (unit_copy D n) (unit_offset D));
 [unfold unit_copy in *;lia|reflexivity].
Qed.
Lemma copy_root D xs n : roots (expand D xs) (unit_copy D n)=1.
Proof.
 change ((if unit_copy D n <? unit_offset D then 0 else 1)=1).
 destruct (Nat.ltb_spec (unit_copy D n) (unit_offset D)); [unfold unit_copy in *;lia|reflexivity].
Qed.
Lemma copy_rooted D xs n (N:n<length xs) : rooted (expand D xs) (unit_copy D n).
Proof.
 split;[apply in_or_app;right;apply in_seq;unfold unit_copy;lia|rewrite copy_root;lia].
Qed.
Lemma rooted_copy D xs x (X:rooted (expand D xs) x) :
 x=unit_copy D (unit_name D x) /\ unit_name D x<length xs.
Proof.
 destruct X as [H K]. change (0<(if x <? unit_offset D then 0 else 1)) in K.
 destruct (Nat.ltb_spec x (unit_offset D));[lia|].
 apply in_app_or in H. destruct H as [H|H].
 - pose proof (old_small D x H);lia.
 - apply in_seq in H. unfold unit_copy,unit_name;lia.
Qed.

Section One.
Context {D:graph} {xs:list nat} (d:graph_ok D) (L:order_of D xs).
Lemma project_live x : live (expand D xs) x -> live D (project D xs x).
Proof.
 intro H. apply in_app_or in H. destruct H as [H|H].
 - now rewrite (old_project D xs x H).
 - apply in_seq in H. unfold project. destruct (Nat.ltb_spec x (unit_offset D)); [lia|].
   apply (root_live L). apply nth_In. unfold unit_name;lia.
Qed.
Lemma expand_ok : graph_ok (expand D xs).
Proof.
 constructor.
 - apply NoDup_app; [apply (once d)|apply seq_NoDup|].
   intros x X H. apply in_seq in H. pose proof (old_small D x X);lia.
 - intros x y X Y. apply old_live. exact (closed_args d _ _ (project_live x X) Y).
 - intros x a X Y. exact (leaf d _ (project_live x X) Y).
Qed.
Lemma named_distinct x y (X:rooted (expand D xs) x) (Y:rooted (expand D xs) y) :
 unit_name D x=unit_name D y -> x=y.
Proof.
 intro E. transitivity (unit_copy D (unit_name D x));[exact (proj1 (rooted_copy X))|].
 rewrite E; symmetry;exact (proj1 (rooted_copy Y)).
Qed.
Definition present : named := Named (unit_name D) expand_ok named_distinct.
Lemma present_signature ar (A:Wiring.Good ar D) : Wiring.Good ar present.
Proof.
 constructor.
 - exact (once expand_ok).
 - intros x X. exact (Wiring.shape A _ (project_live x X)).
 - exact (closed_args expand_ok).
Qed.
Lemma present_single x (X:rooted present x) : roots present x=1.
Proof.
 rewrite (proj1 (rooted_copy X)). apply copy_root.
Qed.
Lemma present_projection x (X:live present x) :
 bisim present D x (project D xs x).
Proof.
 exists (fun u v=>live present u /\ project D xs u=v). split;[|auto].
 intros u v [U <-]. split;[exact U|]. split;[apply project_live;auto|].
 split;[reflexivity|].
 change (Forall2 (fun u v=>live present u /\ project D xs u=v) (args D (project D xs u)) (args D (project D xs u))).
 apply all_diagonal. intros y Y. pose proof (closed_args d _ _ (project_live u U) Y) as Q.
 split;[apply old_live|apply old_project];auto.
Qed.
Lemma present_original x (X:live D x) : bisim present D x x.
Proof.
 pose proof (present_projection x (old_live D xs x X)) as P.
 now rewrite (old_project D xs x X) in P.
Qed.
Lemma present_values : equal_values present D.
Proof.
 split;intros x X.
 - exists (project D xs x);apply present_projection;auto.
 - exists x;apply present_original;auto.
Qed.
Lemma present_positive a : positive present a <-> positive D a.
Proof.
 split;apply value_positive.
 - apply (proj1 present_values).
 - intros x X. exists x. now apply bisim_sym,present_original.
Qed.
Lemma present_occurs a : occurs present a <-> occurs D a.
Proof.
 split;intros [x [X A]].
 - exists (project D xs x);split;[apply project_live;auto|exact A].
 - exists x. split;[now apply old_live|].
   change (label D (project D xs x)=inr a). now rewrite (old_project D xs x X).
Qed.
Lemma present_at n x (N:nth_error xs n=Some x) :
 rooted present (unit_copy D n) /\ name present (unit_copy D n)=n /\
 bisim present D (unit_copy D n) x.
Proof.
 assert (T:n<length xs) by (apply nth_error_Some;congruence).
 split;[apply copy_rooted;auto|]. split;[apply copy_name|].
 pose proof (present_projection _ (proj1 (copy_rooted D xs T))) as P.
 now rewrite copy_project, (nth_error_nth xs n 0 N) in P.
Qed.
End One.

Lemma owner_at (xs:list nat) n (N:n<length xs) :
 exists x, nth_error xs n=Some x.
Proof. exists (nth n xs 0);apply nth_error_nth';auto. Qed.
Lemma at_bound (xs:list nat) n x (N:nth_error xs n=Some x) : n<length xs.
Proof. apply nth_error_Some;congruence. Qed.

Lemma value_inverse D E (A:equal_values D E) : equal_values E D.
Proof.
 split;intros x X.
 - destruct (proj2 A x X) as [y Y]. exists y;now apply bisim_sym.
 - destruct (proj1 A x X) as [y Y]. exists y;now apply bisim_sym.
Qed.
Lemma value_compose D E F (A:equal_values D E) (B:equal_values E F) :
 equal_values D F.
Proof.
 split;intros x X.
 - destruct (proj1 A x X) as [y Y].
   destruct (proj1 B y (proj1 (proj2 (bisim_step Y)))) as [z Z].
   exists z;exact (bisim_trans Y Z).
 - destruct (proj2 B x X) as [y Y].
   destruct (proj2 A y (proj1 (bisim_step Y))) as [z Z].
   exists z;exact (bisim_trans Z Y).
Qed.

Definition occurrence_face D E xs ys :=
 pairing D E xs ys /\
 (forall a,occurs D a <-> occurs E a) /\
 (forall a,positive D a <-> positive E a) /\
 (forall x y,paired_at xs ys x y -> forall a,label D x=inr a <-> label E y=inr a).

Section Two.
Context {D E:graph} {xs ys:list nat} (d:graph_ok D) (e:graph_ok E)
 (L:order_of D xs) (R:order_of E ys).
Lemma present_paired n (N:n<length xs) (M:n<length ys) :
 mates (present d L) (present e R) (unit_copy D n) (unit_copy E n).
Proof.
 split;[apply copy_rooted;auto|]. split;[apply copy_rooted;auto|].
 split;[change (unit_name D (unit_copy D n)=unit_name E (unit_copy E n));now rewrite !copy_name|].
 change (roots (expand D xs) (unit_copy D n)=roots (expand E ys) (unit_copy E n)).
 now rewrite !copy_root.
Qed.
Lemma from_mates x y (M:mates (present d L) (present e R) x y) :
 paired_at xs ys (project D xs x) (project E ys y).
Proof.
 destruct M as [X [Y [A _]]].
 change (unit_name D x=unit_name E y) in A.
 destruct (rooted_copy X) as [F B], (rooted_copy Y) as [G C].
 exists (unit_name D x). split.
 - rewrite F at 2. rewrite copy_project. apply nth_error_nth';auto.
 - rewrite A. rewrite G at 2. rewrite copy_project. apply nth_error_nth';auto.
Qed.
Lemma present_aligned : pairing D E xs ys <-> aligned (present d L) (present e R).
Proof.
 split.
 - intros [_ [_ W]]. split.
   + intros x X. destruct (rooted_copy X) as [F B].
     exists (unit_copy E (unit_name D x)). rewrite F at 1. apply present_paired;lia.
   + intros y Y. destruct (rooted_copy Y) as [F B].
     exists (unit_copy D (unit_name E y)). rewrite F at 2. apply present_paired;lia.
 - intros [F B]. split;[exact L|]. split;[exact R|].
   assert (H:forall n,n<length xs -> n<length ys).
   { intros n N. destruct (F _ (copy_rooted D xs N)) as [y [_ [Y [A _]]]].
     change (unit_name D (unit_copy D n)=unit_name E y) in A.
     rewrite copy_name in A. rewrite A; exact (proj2 (rooted_copy Y)). }
   assert (K:forall n,n<length ys -> n<length xs).
   { intros n N. destruct (B _ (copy_rooted E ys N)) as [x [X [_ [A _]]]].
     change (unit_name D x=unit_name E (unit_copy E n)) in A.
     rewrite copy_name in A. rewrite <-A; exact (proj2 (rooted_copy X)). }
   specialize (H (length ys));specialize (K (length xs));lia.
Qed.

Theorem present_indexed :
 indexed_sharing D E xs ys <-> indexed (present d L) (present e R).
Proof.
 split.
 - intros [A [J B]]. split.
   + exact (value_compose (present_values d L)
          (value_compose A (value_inverse (present_values e R)))).
   + split;[apply present_aligned;auto|].
     intros x y M. pose proof (paired_point B (from_mates M)) as F.
     exact (bisim_trans (present_projection d L x (proj1 (proj1 M)))
       (bisim_trans F (bisim_sym (present_projection e R y (proj1 (proj1 (proj2 M))))))).
 - intros [A [J B]]. apply present_aligned in J. split.
   + exact (value_compose (value_inverse (present_values d L))
          (value_compose A (present_values e R))).
   + split;[exact J|]. apply listed_pairs;[exact (proj2 (proj2 J))|].
     intros x y [n [X Y]]. pose proof (present_paired (at_bound xs n X)
                                                      (at_bound ys n Y)) as M.
     exact (bisim_trans (bisim_sym (proj2 (proj2 (present_at d L n X))))
        (bisim_trans (B _ _ M) (proj2 (proj2 (present_at e R n Y))))).
Qed.

Theorem present_face :
 occurrence_face D E xs ys <-> face (present d L) (present e R).
Proof.
 unfold face,occurrence_face. rewrite present_aligned.
 assert (V:(forall a, occurs (present d L) a <-> occurs (present e R) a) <->
           (forall a, occurs D a <-> occurs E a)).
 { split;intros H a; [specialize (H a);now rewrite !present_occurs in H|
                        rewrite !present_occurs;apply H]. }
 assert (P:(forall a, positive (present d L) a <-> positive (present e R) a) <->
           (forall a, positive D a <-> positive E a)).
 { split;intros H a; [specialize (H a);now rewrite !present_positive in H|
                        rewrite !present_positive;apply H]. }
 rewrite V,P. split;intros [J [U [W M]]];split;[exact J| |exact J|];
 split;[exact U| |exact U|];split;[exact W| |exact W|].
 - intros x y H a. exact (M _ _ (from_mates H) a).
 - intros x y [n [X Y]] a.
   specialize (M _ _ (present_paired (at_bound xs n X) (at_bound ys n Y)) a).
   change (label D (project D xs (unit_copy D n))=inr a <->
           label E (project E ys (unit_copy E n))=inr a) in M.
   now rewrite !copy_project,(nth_error_nth xs n 0 X),(nth_error_nth ys n 0 Y) in M.
Qed.
End Two.

(* The old developed indexed relation on unit copies thus gives a
   constructive representation of ordinary sharing. *)
Theorem sharing_iff_present D E (d:graph_ok D) (e:graph_ok E) :
 sharing D E <->
 exists xs ys (L:order_of D xs) (R:order_of E ys), indexed (present d L) (present e R).
Proof.
 split.
 - intro A. destruct (proj1 (sharing_iff_occurrences E d) A) as [xs [ys J]].
   destruct (proj1 (proj2 J)) as [L [R _]].
   exists xs,ys,L,R. apply present_indexed;auto.
 - intros [xs [ys [L [R J]]]]. apply present_indexed in J. exact (forget_occurrences J).
Qed.
