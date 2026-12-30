From Coq Require Import List Arith Bool Permutation.
Require Import Sharing Indexed ChurchRosser Interface Protocol Covers CutPlan NamedWeakening.
Import ListNotations.
Set Implicit Arguments.
Definition empty : named.
Proof.
 refine (@Named (Graph [] (fun _=>inl 0) (fun _=>[]) (fun _=>0)) (fun _=>0) _ _).
 - constructor;[constructor|intros x y []|intros x a []].
 - intros x y [[]].
Defined.
Section Pieces.
Variable A:piece->named.
Lemma forms_nil : forms A [] empty.
Proof. split;[intros p []|split;[intros y []|intros y [[]]]]. Qed.
Lemma forms_one p : forms A [p] (A p).
Proof.
 assert (T:forall x,rooted (A p) x -> mates (A p) (A p) x x) by (unfold mates;auto).
 split.
 - intros i [<-|[]]. split.
   + intros x X. exists x. apply bisim_refl;auto using well.
   + intros x X. exists x. split;auto. apply bisim_refl;auto using well. exact (proj1 X).
 - split.
   + intros y Y. exists p,y. simpl. split;auto. apply bisim_refl;auto using well.
   + intros y Y. exists p,y. simpl. auto.
Qed.
Lemma through D P Q : provides D P -> provides P Q -> provides D Q.
Proof.
 intros [I J] [K L]. split.
 - intros x X. destruct (I x X) as [y Y]. destruct (K y (proj1 (proj2 (bisim_step Y)))) as [z Z].
   exists z;eauto using bisim_trans.
 - intros x X. destruct (J x X) as [y [Y B]]. destruct (L y (proj1 (proj2 Y))) as [z [Z C]].
   exists z;eauto using bisim_trans,mate_cat.
Qed.
Lemma forms_append l r P Q R : forms A l P -> forms A r Q -> together P Q R -> forms A (l++r) R.
Proof.
 intros [F [B C]] [G [H K]] [I [J [T U]]]. split.
 - intros p Y. apply in_app_iff in Y. destruct Y;eauto using through.
 - split.
   + intros y Y. destruct (T _ Y) as [[x X]|[x X]].
     * destruct (B x (proj1 (bisim_step X))) as [p [z [Z L]]].
       exists p,z;split;[apply in_or_app;auto|eauto using bisim_trans].
     * destruct (H x (proj1 (bisim_step X))) as [p [z [Z L]]].
       exists p,z;split;[apply in_or_app;auto|eauto using bisim_trans].
   + intros y Y. destruct (U _ Y) as [[x X]|[x X]].
     * destruct (C x (proj1 X)) as [p [z [Z L]]].
       exists p,z;split;[apply in_or_app;auto|eauto using mate_cat].
     * destruct (K x (proj1 X)) as [p [z [Z L]]].
       exists p,z;split;[apply in_or_app;auto|eauto using mate_cat].
Qed.
End Pieces.
Section Mixed.
Variable A:piece->named.
Lemma sub_form l r P Q (F:forms A l P) (G:forms A r Q) (L:incl l r) : provides P Q.
Proof.
 split.
 - intros x X. destruct (proj1 (proj2 F) _ X) as [p [z [I B]]].
   destruct (proj1 (proj1 G p (L _ I)) z (proj1 (bisim_step B))) as [y C].
   exists y;eauto using bisim_sym,bisim_trans.
 - intros x X. destruct (proj2 (proj2 F) _ X) as [p [z [I M]]].
   exact (using_root (proj1 F p I) (proj1 G p (L _ I)) M).
Qed.
Lemma forms_unique l P Q (F:forms A l P) (G:forms A l Q) : indexed P Q.
Proof.
 destruct (sub_form F G (incl_refl l)) as [I J]. destruct (sub_form G F (incl_refl l)) as [K L].
 split;[split;[exact I|intros y Y;destruct (K _ Y);eauto using bisim_sym]|].
 split;[split;intros x X;[destruct (J _ X) as [y [M _]]|destruct (L _ X) as [y [M _]]];eauto using mate_rev|].
 intros x y M. destruct (J x (proj1 M)) as [z [N B]]. now rewrite (mate_unique M N).
Qed.
Lemma forms_perm l r P (K:Permutation l r) (F:forms A l P) : forms A r P.
Proof.
 destruct F as [F [G H]]. split.
 - intros p I;apply F;eapply Permutation_in;[apply Permutation_sym;exact K|auto].
 - split;intros x X;[destruct (G _ X) as [p [y [I B]]]|destruct (H _ X) as [p [y [I B]]]];
     exists p,y;split;auto;eapply Permutation_in;eauto.
Qed.
Variable U:list nat.
Definition owns := forall p x,In (fst p) U -> rooted (A p) x -> name (A p) x=fst p.
Hypothesis O:owns.
Lemma represented l P (F:forms A l P) (L:legal U (ids l)) x : rooted P x -> In (name P x) (ids l).
Proof.
 intros X. destruct (proj2 (proj2 F) _ X) as [p [y [I [Y [_ [N _]]]]]].
 rewrite <-N,(@O p y (proj1 L _ (in_map fst l p I)) Y). now apply in_map.
Qed.
Lemma materialize l (L:legal U (ids l)) : exists P, forms A l P.
Proof.
 induction l as [|p l IH];[exists empty;apply forms_nil|].
 pose proof (add_legal L) as J. destruct (IH J) as [Q G].
 assert (D:distinct_roots (A p) Q).
 { intros x y X Y N. rewrite (@O p x (proj1 L _ (or_introl eq_refl)) X) in N.
   pose proof (@represented l Q G J y Y) as I. rewrite <-N in I. exact (proj1 (proj1 (NoDup_cons_iff _ _) (proj2 L)) I). }
 destruct (@sum_exists _ _ D) as [R T]. exists R;exact (forms_append (forms_one A p) G T).
Qed.

Variable m:nat->bool.
Definition guarded := forall p, In (fst p) U -> free m (A p).
Hypothesis Gd:guarded.
Lemma forms_free l P (F:forms A l P) (L:legal U (ids l)) : free m P.
Proof.
 intros y a Y. destruct (proj2 (proj2 F) _ Y) as [p [x [I B]]].
 apply (provided_free (Gd p (proj1 L _ (in_map fst l p I))) (proj1 F p I) B).
Qed.

Local Lemma legal_permute l r (K:Permutation l r) (L:legal U l) : legal U r.
Proof.
 destruct L as [I D]. split.
 - intros x X. apply I. eapply Permutation_in;[exact (Permutation_sym K)|exact X].
 - exact (Permutation_NoDup K D).
Qed.
Local Lemma legal_parts l r (L:legal U (ids (l++r))) :
 legal U (ids l) /\ legal U (ids r) /\ (forall x, In x (ids l) -> ~In x (ids r)).
Proof.
 rewrite ids_app in L. destruct L as [I D].
 split;[split;[intros x X;apply I,in_or_app;auto|eapply NoDup_app_remove_r;exact D]|].
 split;[split;[intros x X;apply I,in_or_app;auto|eapply NoDup_app_remove_l;exact D]|].
 intros x X Y. apply in_split in Y as [a [b E]]. rewrite E,app_assoc in D.
 apply (NoDup_remove_2 _ _ _ D). apply in_or_app;left. apply in_or_app;auto.
Qed.

Variable rules:Rel named.
Hypothesis W:weakening rules.
Definition exchange l r :=
 Permutation (ids l) (ids r) /\
 (legal U (ids l) -> exists P Q,forms A l P /\ forms A r Q /\ travel rules m P Q).

Theorem exchange_stable : stable U exchange.
Proof.
 constructor.
 - intros a b K. split;[apply Permutation_map;auto|].
   intros J. destruct (materialize a J) as [P F].
   exists P,P. split;[exact F|]. split;[exact (forms_perm K F)|].
   apply travel_index;[exact (forms_free F J)|apply named_refl].
 - intros a b [K H]. split;[apply Permutation_sym;auto|].
   intros J. destruct (H (legal_permute (Permutation_sym K) J)) as [P [Q [F [G V]]]].
   exists Q,P. auto using travel_reverse.
 - intros a b c [K H] [L S]. split;[exact (Permutation_trans K L)|].
   intros J. destruct (H J) as [P [Q [F [G V]]]].
   destruct (S (legal_permute K J)) as [Q' [R [G' [B T]]]].
   exists P,R. split;auto. split;auto.
   eapply travel_join;[exact V|]. eapply travel_join;[|exact T].
   exact (travel_index rules (proj1 (proj2 V)) (forms_unique G G')).
 - intros a b t [K H] E J.
   split;[rewrite !ids_app,E;apply Permutation_refl|]. intros _.
   destruct (legal_parts a t J) as [La [Lt Dis]].
   destruct (H La) as [P [Q [F [G V]]]].
   destruct (materialize t Lt) as [R B].
   assert (D:distinct_roots P R).
   { intros x y X Y N. pose proof (represented F La X) as M. rewrite N in M.
     exact (Dis _ M (represented B Lt Y)). }
   assert (D':distinct_roots Q R).
   { intros x y X Y N. pose proof (represented G (legal_permute K La) X) as M.
     rewrite N,<-E in M. exact (Dis _ M (represented B Lt Y)). }
   destruct (@sum_exists _ _ D) as [X S],(@sum_exists _ _ D') as [Y T].
   exists X,Y. split;[exact (forms_append F B S)|].
   split;[exact (forms_append G B T)|].
   exact (@W _ _ _ _ _ _ V (forms_free B Lt) D S T).
Qed.
End Mixed.
