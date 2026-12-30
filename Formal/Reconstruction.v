(* Proposition 60. A single sprout for each boundary pair (source,head),
   irrespective of how many argument indices cross that pair. *)
Require Import Wiring Atoms.
From Coq Require Import List Arith Lia Bool Arith.Cantor.
Import ListNotations.
Set Implicit Arguments.

Inductive reached (d:Drag) (seeds:list nat) : nat->Prop :=
| seed x : In x seeds -> reached d seeds x
| succ_from x y : reached d seeds x -> In y (exits d x) -> reached d seeds y.
Definition hereditary d (p:nat->bool) :=
 forall x y, In x (names d) -> p x=true -> In y (exits d x) -> p y=true.
Lemma hereditary_dec d (p:nat->bool) :
 hereditary d p \/
 exists x y, In x (names d) /\ p x=true /\ In y (exits d x) /\ p y=false.
Proof.
 destruct (existsb (fun x => p x && existsb (fun y=>negb (p y)) (exits d x))
                   (names d)) eqn:E.
 - apply existsb_exists in E. destruct E as [x [X A]]. apply andb_true_iff in A.
   destruct A as [P A]. apply existsb_exists in A. destruct A as [y [Y B]].
   apply negb_true_iff in B. right. eauto 6.
 - left. intros x y X P Y. destruct (p y) eqn:Q; auto. exfalso.
   apply Bool.diff_false_true. rewrite <- E. apply existsb_exists. exists x. split;auto.
   apply andb_true_iff. split;auto. apply existsb_exists;exists y. rewrite Q;auto.
Qed.
Lemma reachable_set ar d seeds : Good ar d -> incl seeds (names d) ->
 exists p:nat->bool, hereditary d p /\ forall x, p x=true <-> reached d seeds x.
Proof.
 intros G I.
 assert (H:forall n b, length (filter (fun x =>negb (b x)) (names d)) < n ->
 (forall x, In x seeds -> b x=true) ->
 (forall x, b x=true -> reached d seeds x) ->
 exists p:nat->bool, hereditary d p /\ forall x, p x=true <-> reached d seeds x).
 { induction n as [|n IH]; intros b L A B; [lia|].
   destruct (hereditary_dec d b) as [T|[x [y [X [P [Y Q]]]]]].
   - exists b. split;auto. intro x;split;auto. intro H.
     assert (K:In x (names d) /\ b x=true).
     { induction H; [auto|]. destruct IHreached as [U J]. split.
       + eapply closed;eauto.
       + eapply T;eauto. }
     tauto.
   - apply IH with (b:=fun z=> (z=?y) || b z).
     + assert (F:length (filter (fun z=>negb ((z=?y)||b z)) (names d)) <
                 length (filter (fun z=>negb (b z)) (names d))).
       { apply filter_strict with (x:=y).
         - intro z. destruct (z=?y);simpl;intuition discriminate.
         - eapply closed;eauto.
         - rewrite Nat.eqb_refl;auto.
         - rewrite Q;auto. } lia.
     + intros z Z. rewrite A;auto. apply orb_true_r.
     + intros z J. apply orb_true_iff in J. destruct J;auto.
       apply Nat.eqb_eq in H. subst. eapply succ_from; [apply B;exact P|exact Y]. }
 set (b:=fun x=>existsb (Nat.eqb x) seeds).
 eapply (H (S (length (filter (fun x=>negb (b x)) (names d)))) b); [lia| |].
 - intros x X. apply existsb_exists. exists x; rewrite Nat.eqb_refl;auto.
 - intros x X. apply existsb_exists in X. destruct X as [y [Y A]]. apply Nat.eqb_eq in A.
   subst;apply seed;auto.
Qed.

Definition port k u v := k + Cantor.to_nat (u,v).
Definition decode k x := snd (Cantor.of_nat (x-k)).
Lemma decode_port k x y : decode k (port k x y)=y.
Proof. unfold decode,port.
 replace (k+Cantor.to_nat (x,y)-k) with (Cantor.to_nat (x,y)) by lia.
 rewrite Cantor.cancel_of_to;auto.
Qed.
Lemma port_injective k x y u v : port k x y=port k u v -> x=u /\ y=v.
Proof.
 unfold port. intro E. apply Nat.add_cancel_l in E.
 apply (f_equal Cantor.of_nat) in E. rewrite !Cantor.cancel_of_to in E.
 inversion E;auto.
Qed.

Definition fresh_from (d:Drag) k :=
 (forall x, In x (names d) -> x<k) /\
 (forall x y, In x (names d) -> lbl d x=inr y -> y<k).
Lemma fresh_exists d : exists k, fresh_from d k.
Proof.
 destruct (high (names d ++ map (tag d) (names d))) as [k B].
 exists k. split.
 - intros x X. apply B. apply in_or_app. now left.
 - intros x y X E. apply B. apply in_or_app. right. apply in_map_iff.
   exists x; split; auto. unfold tag; rewrite E;auto.
Qed.
Section Cut.
Variable d:Drag.
Variable i:nat->bool.
Variable k:nat.
Definition inside := filter i (names d).
Definition outside := filter (fun x=>negb (i x)) (names d).
Definition ports :=
 nodup Nat.eq_dec (flat_map (fun u=>map (port k u) (filter i (exits d u))) outside).
Definition sever u v := if i u then v else if i v then port k u v else v.
Definition cut_ex x := if x <? k then map (sever x) (exits d x) else [].
Definition cut_label x : nat+nat := if x <? k then lbl d x else inr (k+decode k x).
Definition new_roots r :=
 if i r then count_occ Nat.eq_dec (flat_map (exits d) outside) r else 0.
Definition cut_roots r := if r <? k then roots d r + new_roots r else 0.
Definition cut l := mkDrag l cut_label cut_ex cut_roots.
Definition subdrag := cut inside.
Definition context := cut (outside ++ ports).
Definition combined := cut (names d ++ ports).
Definition attach : Board := fun x=>if in_dec Nat.eq_dec x ports then Some (decode k x) else None.
Variables (ar:nat->nat).
Hypotheses (G:Good ar d) (H:hereditary d i) (F:fresh_from d k).
Lemma ins x : In x inside <-> In x (names d) /\ i x=true.
Proof. apply filter_In. Qed.
Lemma out x : In x outside <-> In x (names d) /\ i x=false.
Proof. unfold outside. rewrite filter_In,negb_true_iff;tauto. Qed.
Lemma boundary p : In p ports <->
 exists u v, In u outside /\ In v (exits d u) /\ i v=true /\ p=port k u v.
Proof.
 unfold ports. rewrite nodup_In,in_flat_map. split.
 - intros [u [U J]]. apply in_map_iff in J. destruct J as [v [E T]]. apply filter_In in T.
   destruct T. exists u,v. auto.
 - intros [u [v [U [T [V ->]]]]]. exists u. split;auto. apply in_map. apply filter_In;auto.
Qed.
Lemma port_high p : In p ports -> k<=p.
Proof. rewrite boundary. intros [u [v [_ [_ [_ ->]]]]]. unfold port;lia. Qed.
Lemma port_inside p : In p ports -> In (decode k p) inside.
Proof.
 rewrite boundary. intros [u [v [U [V [M ->]]]]]. rewrite decode_port.
 apply ins. apply out in U. split;auto. eapply closed; eauto;tauto.
Qed.
Lemma old_not_port x : In x (names d) -> ~In x ports.
Proof.
 intros X Y. pose proof (proj1 F _ X). pose proof (port_high _ Y). lia.
Qed.
Lemma old_wire x : In x (names d) -> attach x=None.
Proof. intros X. unfold attach. destruct in_dec; [exfalso;now apply (old_not_port x X)|auto]. Qed.
Lemma port_wire x : In x ports -> attach x=Some (decode k x).
Proof. intro X. unfold attach. destruct in_dec;intuition. Qed.
Lemma wire_desc x y : attach x=Some y -> In x ports /\ y=decode k x.
Proof. unfold attach. destruct in_dec;intuition congruence. Qed.
Lemma cut_old x : In x (names d) ->
 cut_ex x=map (sever x) (exits d x) /\ cut_label x=lbl d x /\
 cut_roots x=roots d x+new_roots x.
Proof.
 intro X. unfold cut_ex,cut_label,cut_roots. rewrite (proj2 (Nat.ltb_lt _ _) (proj1 F _ X));auto.
Qed.
Lemma cut_port p : In p ports ->
 cut_ex p=[] /\ cut_label p=inr (k+decode k p) /\ cut_roots p=0.
Proof.
 intro X. unfold cut_ex,cut_label,cut_roots. rewrite (proj2 (Nat.ltb_ge _ _) (port_high _ X));auto.
Qed.
Lemma preserve_inside x : In x inside -> cut_ex x=exits d x.
Proof.
 rewrite ins. intros [X P]. rewrite (proj1 (cut_old x X)). rewrite <- (map_id (exits d x)) at 2.
 apply map_ext. intro y. unfold sever. rewrite P. reflexivity.
Qed.
Lemma preserve_outside x : In x outside -> cut_roots x=roots d x.
Proof.
 rewrite out. intros [X P]. rewrite (proj2 (proj2 (cut_old x X))).
 unfold new_roots; rewrite P;lia.
Qed.
Lemma cut_good l : NoDup l ->
 (forall x, In x l -> In x (names d) \/ In x ports) ->
 (forall x y, In x l -> In y (cut_ex x) -> In y l) -> Good ar (cut l).
Proof.
 intros N M J. constructor;auto. intros x X.
 change (length (cut_ex x)=degree ar (cut_label x)).
 destruct (M x X) as [Y|Y].
 - destruct (cut_old x Y) as [A [B _]]. rewrite A,B,length_map. apply G;auto.
 - destruct (cut_port x Y) as [A [B _]]. rewrite A,B. auto.
Qed.
Lemma subdrag_good : Good ar subdrag.
Proof.
 apply cut_good.
 - apply NoDup_filter, G.
 - intros x X. rewrite ins in X;tauto.
 - intros x y X Y. rewrite (preserve_inside x X) in Y. rewrite ins in X.
   apply ins. destruct X. split;[eapply closed|eapply H];eauto.
Qed.
Lemma context_closed x y : In x (outside++ports) -> In y (cut_ex x) -> In y (outside++ports).
Proof.
 rewrite !in_app_iff. intros [X|X] Y.
 - pose proof X as O. rewrite out in X. destruct X as [X I].
   rewrite (proj1 (cut_old x X)) in Y. apply in_map_iff in Y.
   destruct Y as [v [<- V]]. unfold sever. rewrite I. destruct (i v) eqn:Z.
   + right. apply boundary. exists x,v. auto.
   + left. apply out. split;auto. eapply closed; eauto.
 - rewrite (proj1 (cut_port x X)) in Y. contradiction.
Qed.
Lemma context_good : Good ar context.
Proof.
 apply cut_good.
 - apply NoDup_app; [apply NoDup_filter,G|apply NoDup_nodup|].
   intros x X. rewrite out in X. apply old_not_port;tauto.
 - intro x. rewrite in_app_iff,out. tauto.
 - apply context_closed.
Qed.
Lemma cover x : In x (names combined) <-> In x (names subdrag) \/ In x (names context).
Proof.
 change (In x (names d++ports) <-> In x inside \/ In x (outside++ports)).
 rewrite !in_app_iff,ins,out. destruct (i x);intuition discriminate.
Qed.
Lemma separate x : In x (names subdrag) -> ~In x (names context).
Proof.
 change (In x inside -> ~In x (outside++ports)). rewrite in_app_iff,ins,out.
 intros [X I] [[_ J]|P];[congruence|exact (old_not_port x X P)].
Qed.
Lemma combined_good : Good ar combined.
Proof.
 apply cut_good.
 - apply NoDup_app; [apply G|apply NoDup_nodup|apply old_not_port].
 - intro;apply in_app_or.
 - intros x y X Y. apply cover in X. apply cover.
   destruct X as [X|X].
   + left. exact (closed subdrag_good x y X Y).
   + right. exact (context_closed x y X Y).
Qed.
Lemma combined_sum : union_data subdrag context combined.
Proof. constructor;[apply cover|intros x X;auto|intros x X;auto]. Qed.
Lemma cut_cross : crossing subdrag context attach.
Proof.
 intros x y E. destruct (wire_desc _ E) as [X ->]. right. split.
 - apply in_or_app;auto.
 - apply port_inside;auto.
Qed.
Lemma chain_cut : chain_ok combined attach.
Proof.
 split.
 - intros x y E. destruct (wire_desc _ E) as [X ->]. split;[apply in_or_app;auto|].
   split;[exists (k+decode k x); apply (proj2 (cut_port x X))|].
   apply cover. left. apply port_inside;auto.
 - intros x R. destruct (split_reach R) as [y [E T]].
   destruct (wire_desc _ E) as [X ->].
   pose proof (port_inside x X) as Y. apply ins in Y.
   pose proof (ge_stop (old_wire _ (proj1 Y)) T) as A.
   exact (old_not_port _ (proj1 Y) (eq_ind_r (fun p=>In p ports) X A)).
Qed.
Lemma cut_resolves u v : In u (names d) -> In v (exits d u) ->
 rho combined attach (sever u v)=v.
Proof.
 intros U V. assert (T:In v (names d)) by (eapply closed;eauto).
 unfold sever. destruct (i u) eqn:X; [apply unchanged,old_wire;auto|].
 destruct (i v) eqn:Y; [|apply unchanged,old_wire;auto].
 assert (Z:In (port k u v) ports).
 { apply boundary. exists u,v. rewrite out. auto. }
 rewrite (rho_step _ chain_cut (port_wire _ Z)),decode_port. apply unchanged,old_wire;auto.
Qed.
Lemma cut_chain u v r : In u (names d) -> In v (exits d u) ->
 (reaches attach (sever u v) r <-> i u=false /\ i v=true /\ v=r).
Proof.
 intros U V. assert (T:In v (names d)) by (eapply closed;eauto).
 split.
 - intro R. assert (J:rho combined attach (sever u v)=r).
   { destruct (split_reach R) as [y [E B]].
     destruct (wire_desc _ E) as [X K]. apply terminal_unique;auto using chain_cut.
     + now right.
     + subst y. pose proof (port_inside _ X) as I. apply ins in I.
       pose proof (old_wire _ (proj1 I)) as N. rewrite <- (ge_stop N B). exact N. }
   rewrite (cut_resolves u v U V) in J.
   destruct (split_reach R) as [y [E B]]. destruct (wire_desc _ E) as [X _].
   unfold sever in X. destruct (i u), (i v); auto; exfalso; now apply (old_not_port v T).
 - intros [A [B <-]]. unfold sever. rewrite A,B.
   assert (Z:In (port k u v) ports) by (apply boundary; exists u,v;rewrite out;auto).
   apply hit. rewrite (port_wire _ Z),decode_port;auto.
Qed.

Lemma row_charge u r l : In u (names d) -> incl l (exits d u) ->
 length (filter (anc combined attach r) (map (sever u) l)) =
 if i u then 0 else if i r then count_occ Nat.eq_dec l r else 0.
Proof.
 intro U. induction l as [|v l I]; intro T; simpl; [destruct (i u),(i r);auto|].
 assert (V:In v (exits d u)) by (apply T;now left).
 assert (Z:incl l (exits d u)) by (intros z A; apply T; now right).
 assert (A:anc combined attach r (sever u v) =
           (negb (i u) && i r && (v=?r))%bool).
 { apply equal_booleans. rewrite (anc_iff _ _ chain_cut),(cut_chain u v r U V).
   rewrite !andb_true_iff,negb_true_iff,Nat.eqb_eq. intuition congruence. }
 rewrite A. destruct (i u),(i r); simpl; try apply (I Z).
 destruct (Nat.eq_dec v r) as [E|N].
 - rewrite E,Nat.eqb_refl. simpl. rewrite I;auto.
 - apply Nat.eqb_neq in N. rewrite N. apply I;auto.
Qed.
Lemma rows_charge l r : incl l (names d) ->
 length (filter (anc combined attach r) (flat_map cut_ex l)) =
 if i r then count_occ Nat.eq_dec
  (flat_map (exits d) (filter (fun x=>negb (i x)) l)) r else 0.
Proof.
 induction l as [|u l I];intro K; simpl;[destruct (i r);auto|].
 assert (U:In u (names d)) by (apply K;now left).
 assert (Z:incl l (names d)) by (intros z A;apply K;now right).
 rewrite (proj1 (cut_old u U)),filter_app,length_app,(I Z),(row_charge u r U (incl_refl _)).
 destruct (i u),(i r);simpl;auto. now rewrite count_occ_app.
Qed.
Lemma ports_empty l : incl l ports -> flat_map cut_ex l=[].
Proof.
 induction l as [|x l I]; intro L; simpl;auto.
 rewrite (proj1 (cut_port x (L x (or_introl eq_refl))));simpl. apply I.
 intros y Y. apply L. now right.
Qed.
Theorem budget_cut r : load combined attach r=new_roots r.
Proof.
 unfold load. assert (E:heads combined=flat_map cut_ex (names d)).
 { unfold heads. change (flat_map cut_ex (names d++ports)=flat_map cut_ex (names d)).
   rewrite flat_map_app,(ports_empty (incl_refl _)),app_nil_r;auto. }
 rewrite E. apply rows_charge. apply incl_refl.
Qed.
Lemma cut_valid : valid combined attach.
Proof.
 split;[apply chain_cut|]. intro r. rewrite budget_cut.
 change (new_roots r <= cut_roots r). unfold cut_roots.
 destruct (r <? k) eqn:Z; [lia|]. apply Nat.ltb_ge in Z.
 unfold new_roots. destruct (i r); [|lia]. apply Nat.le_0_r.
 apply (proj1 (count_occ_not_In _ _ _)). intro T. apply in_flat_map in T.
 destruct T as [u [U V]]. apply out in U.
 assert (R:In r (names d)) by (eapply closed;eauto;tauto).
 pose proof (proj1 F _ R);lia.
Qed.
Theorem reconstruct_equal : same (wired combined attach) d.
Proof.
 assert (N:names (wired combined attach)=names d).
 { change (filter (keep attach) (names d ++ ports)=names d).
   assert (A:forall l,incl l (names d) -> filter (keep attach) l=l).
   { induction l as [|x l I];simpl;auto. intro K.
     rewrite (proj2 (kept _ _) (old_wire x (K _ (or_introl eq_refl)))), I;auto.
     intros y Y;apply K;now right. }
   assert (B:forall l,incl l ports -> filter (keep attach) l=[]).
   { induction l as [|x l I];simpl;auto. intro K.
     unfold keep at 1. rewrite (port_wire x (K _ (or_introl eq_refl))).
     apply I. intros y Y;apply K;now right. }
   rewrite filter_app,A,B,app_nil_r; auto;apply incl_refl. }
 constructor; [exact N| | |]; intros x X; rewrite N in X.
 - apply (proj2 (cut_old x X)).
 - change (map (rho combined attach) (cut_ex x) = exits d x).
   rewrite (proj1 (cut_old x X)), map_map. rewrite <- (map_id (exits d x)) at 2.
   apply map_ext_in. intros y Y. apply cut_resolves; auto.
 - change (cut_roots x-load combined attach x=roots d x).
   rewrite (proj2 (proj2 (cut_old x X))),budget_cut. lia.
Qed.

(* Every occurrence of an active label is active and has the very
   same immediate target. Different boundary sources may share a label. *)
Lemma uniform_ports x y z : attach x=Some z -> In y (names combined) ->
 lbl combined x=lbl combined y -> attach y=Some z.
Proof.
 intros E Y L. destruct (wire_desc _ E) as [X ->].
 change (cut_label x=cut_label y) in L. rewrite (proj1 (proj2 (cut_port x X))) in L.
 apply in_app_or in Y. destruct Y as [Y|Y].
 - rewrite (proj1 (proj2 (cut_old y Y))) in L. symmetry in L.
   pose proof (proj2 F y _ Y L). lia.
 - rewrite (proj1 (proj2 (cut_port y Y))) in L.
   rewrite (port_wire y Y). injection L; intros. f_equal;lia.
Qed.
Definition reconstruction (arity:nat->nat) :=
 Good arity subdrag /\ Good arity context /\ Good arity combined /\
 (forall x, In x (names subdrag) -> ~In x (names context)) /\
 union_data subdrag context combined /\
 (forall x, In x (names subdrag) -> roots subdrag x=roots combined x) /\
 (forall x, In x (names context) -> roots context x=roots combined x) /\
 crossing subdrag context attach /\
 (forall x y z, attach x=Some z -> In y (names combined) ->
             lbl combined x=lbl combined y -> attach y=Some z) /\
 valid combined attach /\ same (wired combined attach) d.
Theorem reconstruct_closed : reconstruction ar.
Proof.
 unfold reconstruction. split;[apply subdrag_good|]. split;[apply context_good|].
 split;[apply combined_good|]. split;[apply separate|]. split;[apply combined_sum|].
 split;[intros;reflexivity|]. split;[intros;reflexivity|].
 split;[apply cut_cross|]. split;[apply uniform_ports|]. split;[apply cut_valid|].
 apply reconstruct_equal.
Qed.
End Cut.

Theorem Proposition60 ar d seeds : Good ar d -> incl seeds (names d) ->
 exists i k, (forall x, i x=true <-> reached d seeds x) /\
 fresh_from d k /\ reconstruction d i k ar.
Proof.
 intros G I. destruct (reachable_set G I) as [i [H M]].
 destruct (fresh_exists d) as [k F]. exists i,k. split;auto. split;auto.
 apply reconstruct_closed;auto.
Qed.
