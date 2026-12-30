(* Positive axioms for forced identifications at vertices and indexed
   incidences. A separate nullary conclusion records a rigid clash. *)
Require Import ColBase ColCloseHorn ColCloseRules.
Import ListNotations.
Set Implicit Arguments.

Inductive atom : Type :=
 | EV (u v:dv) | EP (p q:dp) | conflict.
Definition atom_eq (x y:atom) : {x=y}+{x<>y}.
Proof. unfold dv,dp in *;repeat decide equality. Defined.

Section Diagram.
Variables (J:list nat) (A:nat->graph) (ds:arrows).

Definition vlist : list dv := flat_map (fun i=>map (pair i) (verts (A i))) J.
Definition plist : list dp := flat_map (fun i=>map (pair i) (pins (A i))) J.

Lemma vlist_spec u : In u vlist <-> vin J A u.
Proof.
 destruct u as [i x];unfold vlist,vin;cbn. rewrite in_flat_map;split.
 - intros [j [I Y]]. apply in_map_iff in Y as [z [E Z]].
   inversion E;subst;auto.
 - intros [I X]. exists i;split;auto. apply in_map;auto.
Qed.

Lemma plist_spec p : In p plist <-> pinin J A p.
Proof.
 destruct p as [i x];unfold plist,pinin;cbn. rewrite in_flat_map;split.
 - intros [j [I Y]]. apply in_map_iff in Y as [z [E Z]].
   inversion E;subst;apply pins_spec in Z;auto.
 - intros [I X]. exists i;split;auto. apply in_map,pins_spec;auto.
Qed.

Definition along (d:nat*nat*cmap) :=
 let '(i,j,f):=d in
 flat_map (fun x=>assert_fact (EV (i,x) (j,cv f x))) (verts (A i)) ++
 flat_map (fun p=>assert_fact (EP (i,p) (j,ci f p))) (pins (A i)).

Definition tails (p q:dp) : list (@clause atom) :=
 match snd p,snd q with
 | Iedge x k,Iedge y l=>
   implies (EP p q)
     (if Nat.eq_dec k l then EV (fst p,x) (fst q,y) else conflict)
 | _,_=>[]
 end.

Definition incidence (p q:dp) :=
 implies (EP p q) (EV (taghead A p) (taghead A q)) ++ tails p q.

Definition operators (u v:dv) : list (@clause atom) :=
 let '(i,x):=u in let '(j,y):=v in
 match label (A i) x,label (A j) y with
 | inl a,inl b =>
   if Nat.eq_dec a b then
    flat_map (fun k=>implies (EV u v) (EP (i,Iedge x k) (j,Iedge y k)))
     (seq 0 (length (args (A i) x)))
   else implies (EV u v) conflict
 | _,_=>[]
 end.

Definition rigid_rules :=
 eq_rules vlist EV ++ eq_rules plist EP ++
 flat_map along ds ++
 flat_map (fun p=>flat_map (incidence p) plist) plist ++
 flat_map (fun u=>flat_map (operators u) vlist) vlist.

Definition closed_v u v := proves atom_eq rigid_rules (EV u v).
Definition closed_p p q := proves atom_eq rigid_rules (EP p q).
Definition clash := proves atom_eq rigid_rules conflict.

Lemma along_spec i j f (P:atom->Prop) :
 models (along (i,j,f)) P <->
 (forall x,live (A i) x->P (EV (i,x) (j,cv f x))) /\
 (forall p,valid (A i) p->P (EP (i,p) (j,ci f p))).
Proof.
 cbn [along]. rewrite models_app,!models_flat. split.
 - intros [B E];split.
   + intros x X;apply models_assert,B,X.
   + intros p U;apply models_assert,E,pins_spec,U.
 - intros [B E];split.
   + intros x X;apply models_assert,B,X.
   + intros p U;apply models_assert,E,pins_spec,U.
Qed.

Lemma tails_spec i x k j y l (P:atom->Prop) (N:~P conflict) :
 models (tails (i,Iedge x k) (j,Iedge y l)) P <->
 (P (EP (i,Iedge x k) (j,Iedge y l)) -> k=l /\ P (EV (i,x) (j,y))).
Proof.
 cbn [tails fst snd]. rewrite models_implies. destruct (Nat.eq_dec k l);tauto.
Qed.

Lemma operators_spec i x j y a b (P:atom->Prop) (N:~P conflict)
 (L:label (A i) x=inl a) (R:label (A j) y=inl b) :
 models (operators (i,x) (j,y)) P <->
 (P (EV (i,x) (j,y)) ->
 label (A i) x=label (A j) y /\
 forall k,k<length (args (A i) x) -> P (EP (i,Iedge x k) (j,Iedge y k))).
Proof.
 cbn [operators]. rewrite L,R. destruct (Nat.eq_dec a b) as [E|D].
 - rewrite models_flat. split.
   + intros M U. split;[congruence|].
     intros k K. specialize (M k ltac:(apply in_seq;lia)).
     exact (proj1 (models_implies _ _ _) M U).
   + intros M k K. apply models_implies. intros U.
     apply in_seq in K. apply (proj2 (M U));lia.
 - rewrite models_implies. split.
   + intros X U;exfalso;auto.
   + intros X U;destruct (X U);congruence.
Qed.
End Diagram.

Definition read_fact (b:dv->dv->bool) (e:dp->dp->bool) (a:atom) :=
 match a with
 | EV x y=>b x y=true
 | EP p q=>e p q=true
 | conflict=>False
 end.

Lemma eq_rules_iff {Y:Type} (all:list Y) (V:Y->Prop) (S:forall x,In x all <->V x)
 (tag:Y->Y->atom) (P:atom->Prop) (b:Y->Y->bool)
 (B:forall x y,P (tag x y)<->b x y=true) :
 models (eq_rules all tag) P <-> eqtable V b.
Proof.
 rewrite eq_rules_spec. split.
 - intros [R [U T]]. constructor.
   + intros x X;apply B,R,S;auto.
   + intros x y X Y' E. apply B,U;[apply S|apply S|apply B];auto.
   + intros x y z X Y' Z E F. apply B,(T x y z);[apply S|apply S|apply S|apply B|apply B];auto.
 - intros [R U T]. split.
   + intros x X;apply B,R,S;auto.
   + split.
     * intros x y X Y' E. apply B,U;[apply S|apply S|apply B];auto.
     * intros x y z X Y' Z E F. apply B,(T x y z);[apply S|apply S|apply S|apply B|apply B];auto.
Qed.

Section Characterization.
Variables (J:list nat) (A:nat->graph) (ds:arrows) (b:dv->dv->bool) (e:dp->dp->bool).
Local Notation P:=(read_fact b e).

Lemma incidence_characterization :
 models (flat_map (fun p=>flat_map (incidence A p) (plist J A)) (plist J A)) P <->
 (forall p q,pinin J A p->pinin J A q->e p q=true->b (taghead A p) (taghead A q)=true) /\
 (forall i x k j y l,pinin J A (i,Iedge x k)->pinin J A (j,Iedge y l)->
    e (i,Iedge x k) (j,Iedge y l)=true-> k=l /\ b (i,x) (j,y)=true).
Proof.
 assert (N:~P conflict) by (cbn;auto).
 rewrite models_flat. split.
 - intros M. split.
   + intros p q X Y. specialize (M p (proj2 (plist_spec J A p) X)).
     rewrite models_flat in M. specialize (M q (proj2 (plist_spec J A q) Y)).
     unfold incidence in M. rewrite models_app,models_implies in M. exact (proj1 M).
   + intros i x k j y l X Y.
     specialize (M (i,Iedge x k) (proj2 (plist_spec J A _) X)).
     rewrite models_flat in M. specialize (M (j,Iedge y l) (proj2 (plist_spec J A _) Y)).
     unfold incidence in M. rewrite models_app,(@tails_spec A i x k j y l P N) in M.
     exact (proj2 M).
 - intros [F G] p X. apply models_flat. intros q Y.
   apply plist_spec in X,Y. unfold incidence. rewrite models_app,models_implies. split.
   + exact (F p q X Y).
   + destruct p as [i [x k|x k]],q as [j [y l|y l]];try apply models_empty.
     apply (proj2 (@tails_spec A i x k j y l P N)). exact (G i x k j y l X Y).
Qed.

Lemma operator_characterization :
 models (flat_map (fun u=>flat_map (operators A u) (vlist J A)) (vlist J A)) P <->
 (forall i x j y,In i J->In j J->internal (A i) x->internal (A j) y->
   b (i,x) (j,y)=true-> label (A i) x=label (A j) y /\
   forall k,k<length (args (A i) x)->e (i,Iedge x k) (j,Iedge y k)=true).
Proof.
 assert (N:~P conflict) by (cbn;auto).
 rewrite models_flat. split.
 - intros M i x j y I K [X [a E]] [Y [c F]].
   specialize (M (i,x) (proj2 (vlist_spec J A (i,x)) (conj I X))).
   rewrite models_flat in M. specialize (M (j,y) (proj2 (vlist_spec J A (j,y)) (conj K Y))).
   exact (proj1 (@operators_spec A i x j y a c P N E F) M).
 - intros M [i x] I. apply models_flat. intros [j y] K.
   apply vlist_spec in I as [I X],K as [K Y]. cbn in I,X,K,Y.
   destruct (label (A i) x) as [a|a] eqn:E,(label (A j) y) as [c|c] eqn:F.
   + apply (proj2 (@operators_spec A i x j y a c P N E F)).
     apply M;unfold internal;eauto.
   + cbn [operators]. rewrite E,F. apply models_empty.
   + cbn [operators]. rewrite E. apply models_empty.
   + cbn [operators]. rewrite E. apply models_empty.
Qed.

Theorem rigid_rules_spec :
 models (rigid_rules J A ds) P <-> rigid_closed J A ds b e.
Proof.
 unfold rigid_rules. rewrite !models_app.
 rewrite (eq_rules_iff _ _ (vlist_spec J A) EV P b ltac:(intros;reflexivity)).
 rewrite (eq_rules_iff _ _ (plist_spec J A) EP P e ltac:(intros;reflexivity)).
 rewrite incidence_characterization,operator_characterization,models_flat. split.
 - intros [B [E [C [[D F] H]]]]. constructor;auto.
   + intros i j f I. specialize (C (i,j,f) I). rewrite along_spec in C. exact (proj1 C).
   + intros i j f I. specialize (C (i,j,f) I). rewrite along_spec in C. exact (proj2 C).
 - intros [B E L R D F H]. split;[exact B|]. split;[exact E|]. split;[|tauto].
   intros [[i j] f] I. apply along_spec. split;[exact (L i j f I)|exact (R i j f I)].
Qed.
End Characterization.
