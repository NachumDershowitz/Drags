(* Duplicated-root comparisons are themselves tests. *)
From Coq Require Import List Arith Bool Lia.
Require Import Sharing Indexed Interface RootMaps Frames Draw ChurchRosser BoundNames
 Protocol Tests CutPlan Comparisons Occurrence89 OccurrenceCalculus FullCalculus FullRewriting
 OccurrenceNumbers RootOrbit RootViews TestUpgradeWitness TestUpgradeMain TestUpgradeClosed.
Require Fresh.
Import ListNotations.
Set Implicit Arguments.

Definition entries (D:named) := map (name D) (RootMaps.support D).
Lemma entry D n : In n (entries D) <-> holds D n.
Proof.
 unfold entries,holds. rewrite in_map_iff.
 split;intros [x [H G]];exists x;[apply support_ok in G|apply support_ok in H];auto.
Qed.
Lemma entries_once D : NoDup (entries D).
Proof.
 apply nd_image;[apply NoDup_filter, (once (well D))|].
 intros x y X Y. apply support_ok in X,Y. apply (distinct D X Y).
Qed.

Definition duplicate_to (z i c:nat) := if Nat.eq_dec c z then i else c.
Definition doublet (D:named) z i :=
 {|sample:={| universe:=z::entries D;pos:=entries D;
    hits:=fun c n=>Nat.eqb (duplicate_to z i c) n;
    eligible:=entries D;change:=eq |};
   deleted:=fun _=>true;reserve:=fun c=>Some(duplicate_to z i c,1);
   destination:=fun _ _=>None|}.
Section Trial.
Context {D:named} {z i:nat}.
Variable C:closed D.
Variable U:holds D i.
Variable V:~holds D z.
Let t:=doublet D z i.
Local Lemma lookup_entry c (H:In c (universe (sample t))) :
 holds D (duplicate_to z i c).
Proof.
 unfold duplicate_to. destruct (Nat.eq_dec c z) as [M|M];auto.
 destruct H as [H|H];[congruence|now apply entry].
Qed.
Lemma double_family : Tests.family D (fun _=>1) t.
Proof.
 constructor.
 - intros n. change (In n (entries D) <-> survives D t n). rewrite entry. split.
   + intros [x [X N]]. exists x. split;auto. split;auto. destruct (C x (proj1 X)) as [b ->]. auto.
   + intros [x [X [N _]]]. now exists x.
 - exact (entries_once D).
 - intros a H K;discriminate.
 - intros c K. unfold allowed. cbn [t doublet reserve sample pos].
   pose proof (lookup_entry K) as H. split;[now apply entry|].
   destruct H as [x [X N]]. exists x. split;auto. split;auto. destruct X;lia.
 - intros c K. unfold regular. now left.
 - intros c a n K T H Y. discriminate.
 - intros c n K H. cbn [hits sample t doublet]. rewrite Nat.eqb_eq. split.
   + intro E. left. exists 1. cbn [reserve t doublet]. now rewrite E.
   + intros [[k M]|[a [_ [_ M]]]];[inversion M;auto|discriminate].
 - intros n c d k j W Z _ H M P. inversion H;lia.
Qed.
Lemma identity_choice : chosen (sample t) (fun x=>x).
Proof.
 intros n H. split;[now right|]. cbn [hits sample t doublet]. apply Nat.eqb_eq.
 unfold duplicate_to. destruct (Nat.eq_dec n z) as [->|K];auto.
 exfalso;now apply V,entry.
Qed.
Lemma identity_slot c : In c (slots (sample t) (fun x=>x) z) <-> In c (universe (sample t)).
Proof. unfold slots;now rewrite nodup_In,map_id. Qed.
Lemma identity_claim c n :
 claim t (slots (sample t) (fun x=>x) z) c n <-> extra D z i c n.
Proof.
 unfold claim. rewrite identity_slot. cbn [sample universe t doublet reserve In].
 unfold duplicate_to,extra. rewrite entry.
 destruct (Nat.eq_dec c z) as [->|K].
 - split;[intros [_ H];inversion H;auto|intros [[H <-]|[_ ->]];[contradiction|auto]].
 - split.
   + intros [[H|H] M];[congruence|inversion M;subst;auto].
   + intros [[H <-]|[H K0]];[auto|congruence].
Qed.

Lemma double_sound p c (H:In c (universe (sample t))) :
 sound_plan (slice D t p c) D.
Proof.
 assert (N:forall j a,~outside (slice D t p c) j a)
  by (intros j a [_ [P _]];exact (no_positive C P)).
 assert (R:forall n a k, register (slice D t p c) n=Some (a,k) ->
       n=c /\ a=inl (duplicate_to z i c) /\ k=1).
 { intros n a k. cbn [register slice]. destruct (Nat.eq_dec n c);[|discriminate].
   intro W. inversion W;auto. }
 constructor.
 - exists (fun _=>[]);intros j a J;split;[intro X;exfalso;exact (N j a X)|contradiction].
 - exists [c]. intros n a k X;left. symmetry. apply (proj1 (R _ _ _ X)).
 - intros j a J P. contradiction (no_positive C P).
 - intros j b a J P. contradiction (N j b P).
 - intros j b a J P. contradiction (N j b P).
 - intros n a k X. destruct (R _ _ _ X) as [_ [-> ->]]. split;[|lia].
   destruct (lookup_entry H) as [x [Y M]]. exists x. split;auto. split;auto.
   destruct (C x (proj1 Y)) as [b ->];auto.
 - intros n m a k j X Y. rewrite (proj1 (R _ _ _ X)),(proj1 (R _ _ _ Y));auto.
 - intros n u k X. destruct (R _ _ _ X) as [_ [A ->]]. injection A as ->.
   destruct (lookup_entry H) as [x [Y M]]. exists x;split;auto. split;auto. destruct Y;lia.
Qed.
End Trial.

Lemma duplicate_copies D E t p (F:face D E)
 (T:forall c,In c (universe (sample t))->sound_plan (slice D t p c) D) :
 exists A,copies D E t p A.
Proof.
 unfold copies. revert T. generalize (universe (sample t)).
 induction l as [|u us IH];intro T;[exists (fun _=>D);intros c I;contradiction|].
 destruct (IH (fun c K=>T _ (or_intror K))) as [B R].
 pose proof (T u (or_introl eq_refl)) as K.
 destruct (plan_drawn K) as [X U]. destruct (plan_available K F) as [Y V].
 exists (fun p:piece=>if Nat.eq_dec (fst p) u then if snd p then Y else X else B p).
 intros c M. cbn [fst snd]. destruct (Nat.eq_dec c u) as [->|J];auto.
 apply R. destruct M;[congruence|auto].
Qed.
Lemma same_depiction D X R S :
 (forall c n, R c n <-> S c n) -> depicts D R X -> depicts D S X.
Proof.
 intros F V. constructor;[exact (values V)| |].
 - intros x Y. destruct (outgoing V Y) as [A [n J]].
   split;auto. exists n. now apply F.
 - intros c n H. apply (realizes V c n),F;auto.
Qed.


Section Necessity.
Variable A:family.
Variables D E:named.
Hypotheses (C:closed D) (B:closed E).

Theorem closed_necessary (H:checked A D E) : forall i,holds D i -> duplication A D E i.
Proof.
 intros i I. destruct H as [S [F T]].
 destruct (Fresh.high (entries D)) as [z J].
 assert (Z:~holds D z) by (intro W;apply entry in W;specialize (J z W);lia).
 set (t:=doublet D z i).
 pose proof (@double_family D z i C I) as G.
 destruct (fresh_alphabet D E []) as [p [d [P _]]].
 destruct (@duplicate_copies D E t p F (@double_sound D z i C I p)) as [M O].
 assert (K:NoDup (universe (sample t))) by
    (constructor;[intro W;apply Z;now apply entry|apply entries_once]).
 assert (U:In z (universe (sample t))) by now left.
 pose proof (T t p M (fun _=>eq_refl) G K P O _ z (@identity_choice D z i Z) U) as R.
 set (l:=slots (sample t) (fun x=>x) z).
 destruct (make_mask D t p l) as [m H].
 destruct (R m H) as [X [Y [O0 [O1 V]]]].
 assert (J0:exists c,In c l) by (exists z;apply identity_slot;auto).
 assert (L0:forall c, In c l -> depicts D (claim t [c]) (M (c,false))).
 { intros c X0. apply identity_slot in X0. exact (copy_shape C C G S X0 (proj1 (O c X0))). }
 assert (L1:forall c, In c l -> depicts E (claim t [c]) (M (c,true))).
 { intros c X0. apply identity_slot in X0. exact (copy_shape C B G S X0 (proj2 (O c X0))). }
 exists z,X,Y. split;auto. split.
 - exact (same_depiction (extra D z i) (@identity_claim D z i Z) (forms_depict L0 J0 O0)).
 - split;[|exact (raw_conversion V)].
   eapply same_depiction;[|exact (forms_depict L1 J0 O1)].
   intros c n. unfold l,t. rewrite (@identity_claim D z i Z). unfold extra.
   now rewrite (root_agreement F).
Qed.
Theorem closed_criterion (F:face D E) (S:singles D) :
 checked A D E <-> (convert (rewrite A) D E /\ forall i,holds D i -> duplication A D E i).
Proof.
 split.
 - intro H. split;[exact (frame_conversion (tested_safe H))|exact (closed_necessary H)].
 - intros [U V]. exact (closed_sufficient C B F S U V).
Qed.
End Necessity.

Lemma duplicate_value (D K0:named) i j z X :
 bisim D D (seek D i) (seek D j) ->
 depicts D (extra K0 z i) X -> depicts D (extra K0 z j) X.
Proof.
 intros H V. constructor;[exact (values V)| |].
 - intros x X0. destruct (outgoing V X0) as [M [n [U|[K _]]]];split;auto.
   + exists n;left;auto.
   + exists j;right;auto.
 - intros c n [U|[-> ->]];[apply (realizes V c n);left;auto|].
   destruct (realizes V z i (or_intror (conj eq_refl eq_refl))) as [y [Y [N B]]].
   exists y. split;auto. split;auto. exact (bisim_trans (bisim_sym H) B).
Qed.

Definition joint_values (D E:named) i j :=
 bisim D D (seek D i) (seek D j) /\ bisim E E (seek E i) (seek E j).
Definition representatives D E L :=
 (forall i, In i L -> holds D i) /\
 (forall j, holds D j -> exists i,In i L /\ joint_values D E i j).
Theorem closed_representatives A D E L
 (C:closed D) (B:closed E) (F:face D E) (S:singles D) (R:representatives D E L) :
 checked A D E <-> (convert (rewrite A) D E /\ forall i,In i L -> duplication A D E i).
Proof.
 rewrite (closed_criterion A C B F S).
 split;intros [H G];split;auto.
 - intros i I;apply G,(proj1 R);auto.
 - intros j J. destruct (proj2 R j J) as [i [I [D0 E0]]].
   destruct (G i I) as [z [X [Y [Z [P [Q V]]]]]].
   exists z,X,Y. split;auto. split;[exact (@duplicate_value D D i j z X D0 P)|].
   split;[exact (@duplicate_value E D i j z Y E0 Q)|exact V].
Qed.

Require NamedWeakening.
Definition swap_perm a b := @Perm (swap a b) (swap a b) (swap_back a b) (swap_back a b).
Lemma swap_first a b : swap_perm a b a=b.
Proof. cbn [swap_perm fn]. unfold swap;now rewrite Nat.eqb_refl. Qed.
Lemma flip X Y P : together X Y P -> together Y X P.
Proof.
 intros [G [H [V W]]]. split;auto. split;auto. split.
 - intros u U. destruct (V u U);auto.
 - intros u U. destruct (W u U);auto.
Qed.
Definition unique (D:named) i := forall x,rooted D x -> name D x=i.
Lemma disjoint_renamed D E i z :
 unique D i -> unique E i -> ~holds D z ->
 distinct_roots D (num (swap_perm i z) E).
Proof.
 intros L R Z x y X Y H. change (name D x=swap_perm i z (name E y)) in H.
 rewrite (R _ Y),swap_first in H. apply Z;now exists x.
Qed.
Lemma sum_duplicate D E i z X :
 holds E i -> unique E i -> singles E -> (forall n,holds D n <-> holds E n) ->
 together E (num (swap_perm i z) E) X -> depicts E (extra D z i) X.
Proof.
 intros [a [A N]] U S K [F [G [H J]]].
 constructor.
 - split;[exact (proj1 F)|]. intros y Y. destruct (H y Y);auto.
 - intros y Y. destruct (J y Y) as [[x [P [_ [M W]]]]|[x [P [_ [M W]]]]].
   + split;[now rewrite <-W,(S x P)|]. exists (name E x). left. split;[apply K;now exists x|auto].
   + split;[exact (eq_trans (eq_sym W) (S x P))|]. exists i;right;split;auto.
     change (swap_perm i z (name E x)=name X y) in M. rewrite (U x P),swap_first in M;auto.
 - intros c n [[R <-]|[-> ->]].
   + apply K in R as [x [P <-]].
     destruct (proj2 F x P) as [y [[_ [Y [Z T]]] V]].
     exists y. rewrite (lookup _ P). auto.
   + destruct (proj2 G a A) as [y [[_ [Y [Z T]]] V]].
     change (swap_perm i z (name E a)=name X y) in Z. rewrite N,swap_first in Z.
     exists y. split;auto. split;auto. now rewrite <-N,(lookup _ A).
Qed.
Theorem closed_at_most_one A D E
 (C:closed D) (B:closed E) (F:face D E) (S:singles D)
 (M:forall i j, holds D i -> holds D j -> i=j) :
 checked A D E <-> convert (rewrite A) D E.
Proof.
 rewrite (closed_criterion A C B F S). split;[tauto|].
 intro T. split;auto. intros i I.
 assert (L:unique D i) by (intros x X;apply M;[now exists x|auto]).
 assert (R:unique E i) by (intros x X;apply M;[apply (root_agreement F);now exists x|auto]).
 destruct (Fresh.high (entries D)) as [z H].
 assert (Z:~holds D z) by (intro W;apply entry in W;specialize (H z W);lia).
 assert (Z':~holds E z) by (now rewrite <- (root_agreement F)).
 pose proof (disjoint_renamed L L Z) as DD.
 pose proof (disjoint_renamed R R Z') as EE.
 pose proof (disjoint_renamed R L Z') as ED.
 destruct (NamedWeakening.sum_exists DD) as [X X0].
 destruct (NamedWeakening.sum_exists EE) as [Y Y0].
 destruct (NamedWeakening.sum_exists ED) as [P P0].
 exists z,X,Y. split;auto. split.
 - exact (sum_duplicate I L S (fun _=>iff_refl _) X0).
 - split.
   + exact (sum_duplicate (proj1 (root_agreement F i) I) R (other_singles F S)
                    (root_agreement F) Y0).
   + pose proof (stages_local A false) as Laws.
     pose proof (@instance_variants A) as V.
     eapply chain.
     * eapply raw_conversion. exact (Occurrence89.weaken Laws V (empty_travel T) (neutral _) DD X0 P0).
     * eapply raw_conversion.
       assert (DE:distinct_roots (num (swap_perm i z) D) E)
         by (intros x y X1 Y1 N;exact (ED _ _ Y1 X1 (eq_sym N))).
       exact (Occurrence89.weaken Laws V (empty_travel (numbered_conversion (swap_perm i z) T))
         (neutral _) DE (flip P0) (flip Y0)).
Qed.
