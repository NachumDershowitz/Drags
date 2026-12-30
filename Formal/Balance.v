(* The balance assertions for a direct step with a residual map. *)
From Coq Require Import List Arith Lia Permutation Bool.
Require Import Sharing Indexed Interface RootMaps Protocol NamedWeakening FiniteStages.
Set Implicit Arguments.
Definition spr G a x := if tag_eq (label G x) (inr a) then true else false.
Definition fibre_mass G a := mass G (spr G a).
Definition balanced (D E:named) :=
 aligned D E /\
 (forall x y,mates D E x y -> forall a,label D x=inr a <-> label E y=inr a) /\
 (forall a,toll D a=toll E a).
Definition visible G := forall a,occurs G a -> positive G a \/ exists x,rooted G x /\ label G x=inr a.
Lemma toll_pos G a : 0<toll G a <-> positive G a.
Proof.
 change (0<length (filter (spr G a) (Wiring.heads G)) <-> positive G a).
 assert (H:forall l:list nat,0<length l <-> exists x,In x l).
 { intros [|x l];simpl;[split;[lia|intros [y []]]|split;[exists x;auto|lia]]. }
 rewrite H. unfold positive,incoming. split;intros [x X];exists x;
 [apply filter_In in X|apply filter_In];unfold spr in *;destruct tag_eq;intuition congruence.
Qed.
Lemma visible_forward (D E:named) a (V:visible D) (F:balanced D E) :
 occurs D a -> occurs E a.
Proof.
 intros H. destruct (V a H) as [L|[x [X Y]]].
 - apply toll_pos in L. rewrite (proj2 (proj2 F)) in L.
   apply toll_pos in L. destruct L as [x [I A]]. exists x. split;auto. exact (incoming_live (well E) x I).
 - destruct (proj1 (proj1 F) _ X) as [y M]. exists y. split.
   + exact (proj1 (proj1 (proj2 M))).
   + exact (proj1 (proj1 (proj2 F) x y M a) Y).
Qed.
Lemma balance_rev D E : balanced D E -> balanced E D.
Proof.
 intros [[A B] [F H]]. split;[split;intros;[destruct (B _ H0)|destruct (A _ H0)];eauto using mate_rev|].
 split;[intros x y M a;symmetry;apply F,mate_rev;auto|intros;symmetry;auto].
Qed.
Lemma balance_face (D E:named) (U:visible D) (V:visible E) (F:balanced D E) : face D E.
Proof.
 split;[exact (proj1 F)|]. split;[intros;split;eauto using visible_forward,balance_rev|].
 split;[intros a;rewrite <- !toll_pos,(proj2 (proj2 F));tauto|exact (proj1 (proj2 F))].
Qed.
Lemma paired_mass D E (F:face D E) a : fibre_mass D a=fibre_mass E a.
Proof.
 unfold fibre_mass. rewrite !trim.
 rewrite <- (vsum_perm _ (proj1 (proj1 (fibre_bijection D E) (proj1 F)))),vsum_map.
 apply Wiring.vsum_ext;intros x X. apply support_ok in X.
 pose proof (per_root (proj1 F) X) as M. rewrite (proj2 (proj2 (proj2 M))).
 pose proof (proj2 (proj2 (proj2 F)) _ _ M a).
 unfold spr. destruct tag_eq,tag_eq;intuition congruence.
Qed.
Lemma sum_mass D C G a (S:beside D C G) :
 fibre_mass G a=fibre_mass D a+fibre_mass C a.
Proof.
 unfold fibre_mass,mass,weight. rewrite <- (vsum_perm _ (proj1 S)),map_id,vsum_plus.
 f_equal;apply Wiring.vsum_ext;intros x X;unfold spr;
 [destruct (proj1 (proj2 S) _ X) as [L [R _]]|destruct (proj2 (proj2 S) _ X) as [L [R _]]];
 now rewrite L,R.
Qed.
Lemma sum_demand D C G a (S:beside D C G) (U:graph_ok D) (V:graph_ok C) :
 toll G a=toll D a+toll C a.
Proof.
 rewrite (toll_intact U (whole_left S)),(toll_intact V (whole_right S)).
 unfold toll,Wiring.heads. rewrite Transport.sum_heads, <- (vsum_perm _ (proj1 S)),map_id,vsum_plus. reflexivity.
Qed.
Lemma toll_pred G a (O:graph_ok G) : toll G a =
 Wiring.vsum (verts G) (fun x=>if spr G a x then Wiring.pred G x else 0).
Proof.
 unfold toll. symmetry. transitivity (Wiring.vsum (verts G)
    (fun x=>count_occ Nat.eq_dec (filter (spr G a) (Wiring.heads G)) x)).
 - apply Wiring.vsum_ext;intros. symmetry;apply Wiring.filter_occ.
 - apply Wiring.occurrence_sum;[exact (once O)|].
   intros x X;apply filter_In in X. exact (incoming_live O x (proj1 X)).
Qed.
Lemma pred_plus G W (g:graph_ok G) (w:Wiring.valid G W) x (L:live (output G W) x) :
 Wiring.pred (output G W) x+roots (output G W) x=Wiring.pred G x+roots G x.
Proof.
 apply output_live in L. destruct L as [X K]. apply keep_iff in K.
 assert (E:Wiring.pred (output G W) x=Wiring.pred G x + Wiring.load G W x).
 { unfold Wiring.pred. rewrite (head_formula g (Wiring.typed (proj1 w))).
   rewrite Wiring.count_filter,Wiring.count_direct. apply Wiring.partition_count; intro y.
   - rewrite !Nat.eqb_eq, (Wiring.anc_iff x y (proj1 w)).
     split; [intro Z;rewrite <-Z;apply Wiring.resolves|].
     intros H;apply Wiring.terminal_unique;auto. apply w.
   - rewrite Nat.eqb_eq,(Wiring.anc_iff x y (proj1 w)). intros ->. apply (Wiring.free (proj1 w)). }
 rewrite E. change (Wiring.pred G x + Wiring.load G W x + (roots G x-Wiring.load G W x)=Wiring.pred G x+roots G x).
 pose proof (proj2 w x). unfold roots;lia.
Qed.
Lemma unbound_demand G W a (g:graph_ok G) (w:Wiring.valid G W) (C:coherent G W)
 (U:positive (output G W) a) :
 toll (output G W) a+fibre_mass (output G W) a=toll G a+fibre_mass G a.
Proof.
 destruct U as [s [S M]]. pose proof (incoming_live (output_ok g w) s S) as H.
 apply output_live in H. destruct H as [Y K]. change (label G s=inr a) in M.
 rewrite (toll_pred a (output_ok g w)),(toll_pred a g).
 unfold fibre_mass,mass,weight. rewrite <- !vsum_add.
 change (Wiring.vsum (filter (keep W) (verts G))
    (fun x=>(if spr G a x then Wiring.pred (output G W) x else 0)+
            (if spr G a x then roots (output G W) x else 0))=
      Wiring.vsum (verts G) (fun x=>(if spr G a x then Wiring.pred G x else 0)+
            (if spr G a x then roots G x else 0))).
 rewrite vsum_filter. apply Wiring.vsum_ext;intros x X. unfold spr.
 destruct (tag_eq (label G x) (inr a)) as [L|N];[|now destruct (keep W x)].
 rewrite (proj1 C x s X Y ltac:(congruence)),K. apply pred_plus;auto.
 apply output_live. split;auto. now rewrite (proj1 C x s X Y ltac:(congruence)).
Qed.
Theorem step_balance D E P Q (F:face D E) (T:forall a,toll D a=toll E a) (B:plug D E P Q) :
 face P Q /\ balanced P Q.
Proof.
 pose proof (interface_products F B) as H. split;auto.
 split;[exact (proj1 H)|]. split;[exact (proj2 (proj2 (proj2 H)))|]. intro a.
 pose proof (proj1 (proj2 (proj2 H)) a) as Y.
 destruct (Nat.eq_dec (toll P a) 0) as [Z|Z].
 { rewrite <- !toll_pos in Y. lia. }
 assert (U:positive P a) by (apply toll_pos;lia).
 pose proof (proj1 Y U) as V.
 destruct B as [C [G [I [W [W' [eta A]]]]]].
 destruct (first_ok A) as [L [O [J [K _]]]], (second_ok A) as [L' [O' [J' [K' _]]]].
 pose proof (paired_mass H a) as M. pose proof (paired_mass F a) as N.
 rewrite (out1 A) in U,M|-*. rewrite (out2 A) in V,M|-*.
 pose proof (unbound_demand O J K U) as R. pose proof (unbound_demand O' J' K' V) as R'.
 rewrite (sum_mass a L),(sum_demand a L (well D) (ctx_ok A)) in R.
 rewrite (sum_mass a L'),(sum_demand a L' (well E) (ctx_ok A)) in R'.
 specialize (T a);lia.
Qed.
Require Import ChurchRosser.
Definition balanced_part (rules:Rel named) (D E:named) :=
 rules D E /\ visible D /\ visible E /\ balanced D E.
Lemma free_face m D E (F:face D E) (U:free m D) : free m E.
Proof.
 intros y a Y L. destruct (proj2 (proj1 F) _ Y) as [x M].
 exact (U x a (proj1 M) (proj2 (proj2 (proj2 (proj2 F)) _ _ M a) L)).
Qed.
Lemma balanced_link rules X Y (B:named_steps (balanced_part rules) X Y) :
 face X Y /\ forall m,free m X -> travel rules m X Y.
Proof.
 destruct (@expose _ X Y B) as [I|[D [E [[L [R [[A [U [V S]]] H]]] [I J]]]]].
 - split;[apply share_face;auto|intros;apply travel_index;auto].
 - destruct (step_balance (balance_face U V S) (proj2 (proj2 S)) H) as [F [_ [_ T]]].
   split.
   + eapply face_chain;[exact (share_face I)|]. exact (face_chain F (share_face (named_sym J))).
   + intros m K. pose proof (free_index K I) as G. pose proof (free_face F G) as G'.
     eapply travel_join;[apply travel_index;[exact K|exact I]|].
     eapply travel_join;[|exact (travel_index rules G' (named_sym J))].
     apply travel_link;auto. right. split;auto. exists L,R;auto.
Qed.
Theorem balanced_conversion rules m X Y :
 convert (named_steps (balanced_part rules)) X Y -> free m X -> travel rules m X Y.
Proof.
 induction 1;intros K.
 - apply travel_index;auto using named_refl.
 - assert (T:travel rules m x y).
   { destruct H as [H|H];destruct (balanced_link H) as [F U].
     - exact (U m K).
     - apply travel_reverse,U. exact (free_face (face_rev F) K). }
   exact (travel_join T (IHpath (proj1 (proj2 T)))).
Qed.
