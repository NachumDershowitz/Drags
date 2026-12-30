(* A finite quotient by a Boolean equivalence on listed elements.
   The representative is the first preferred member if one exists.
   Membership, comparison and the resulting numbering are constructive. *)
From Coq Require Import List Bool Arith Lia.
Import ListNotations.
Set Implicit Arguments.

Section Choice.
Context {X:Type}.
Variables (all:list X) (eqv:X->X->bool) (wanted:X->bool).
Hypotheses
 (refl:forall x,In x all -> eqv x x=true)
 (sym:forall x y,In x all -> In y all -> eqv x y=true -> eqv y x=true)
 (trans:forall x y z,In x all -> In y all -> In z all ->
           eqv x y=true -> eqv y z=true -> eqv x z=true).

Definition ordered := filter wanted all ++ all.
Definition candidates x := filter (eqv x) ordered.
Definition choose x := hd x (candidates x).

Lemma order_spec x : In x ordered <-> In x all.
Proof.
 unfold ordered;rewrite in_app_iff,filter_In;tauto.
Qed.
Lemma candidate x y : In y (candidates x) <-> In y all /\ eqv x y=true.
Proof. unfold candidates;rewrite filter_In,order_spec;tauto. Qed.
Lemma choose_spec x (U:In x all) : In (choose x) all /\ eqv x (choose x)=true.
Proof.
 apply candidate. assert (A:In x (candidates x)) by (apply candidate;auto).
 unfold choose. destruct (candidates x);[contradiction|now left].
Qed.
Lemma choose_wanted x (U:In x all) (W:wanted x=true) : wanted (choose x)=true.
Proof.
 assert (A:In x (filter (eqv x) (filter wanted all))).
 { rewrite !filter_In;auto. }
 unfold choose,candidates,ordered. rewrite filter_app.
 destruct (filter (eqv x) (filter wanted all)) as [|y l] eqn:E;[contradiction|].
 assert (I:In y (filter (eqv x) (filter wanted all))) by (rewrite E;now left).
 rewrite !filter_In in I. exact (proj2 (proj1 I)).
Qed.
Lemma choose_same x y (U:In x all) (V:In y all) (E:eqv x y=true) :
 choose x=choose y.
Proof.
 assert (T:candidates x=candidates y).
 { apply filter_ext_in. intros z Z. apply order_spec in Z.
   apply eq_true_iff_eq. split;intros G.
   - exact (trans V U Z (sym U V E) G).
   - exact (trans U V Z E G). }
 assert (A:In y (candidates y)) by (apply candidate;auto).
 unfold choose. rewrite T. destruct (candidates y);[contradiction|reflexivity].
Qed.
Lemma choose_iff x y (U:In x all) (V:In y all) :
 choose x=choose y <-> eqv x y=true.
Proof.
 split;[|apply choose_same;auto].
 intros E. destruct (choose_spec _ U) as [A B],(choose_spec _ V) as [C F].
 rewrite E in B. exact (trans U C V B (sym V C F)).
Qed.
Lemma choose_fixed x (U:In x all) : choose (choose x)=choose x.
Proof.
 destruct (choose_spec _ U) as [A B]. symmetry;exact (choose_same U A B).
Qed.
End Choice.

Section Numbering.
Context {X:Type} (dec:forall u v:X,{u=v}+{u<>v}).
Fixpoint index (x:X) (l:list X) :=
 match l with
 | []=>0
 | y::k=>if dec y x then 0 else S (index x k)
 end.
Lemma index_spec x l d (I:In x l) :
 index x l<length l /\ nth (index x l) l d=x.
Proof.
 induction l as [|y t IH];[contradiction|].
 cbn in *. destruct (dec y x);[split;auto;lia|]. destruct (IH ltac:(tauto));split;auto;lia.
Qed.
Lemma index_back n l d (D:NoDup l) (N:n<length l) :
 index (nth n l d) l=n.
Proof.
 destruct (index_spec _ _ d (@nth_In X n l d N)) as [B E].
 apply ((proj1 (NoDup_nth l d)) D);auto.
Qed.
End Numbering.


(* Distributed numbering of a distinguished subset of classes.
   Each owner has its own contiguous set of occurrence indices. *)
Section Buckets.
Context {X:Type} (dec:forall u v:X,{u=v}+{u<>v})
 (all:list X) (represent:X->X) (accept:X->bool) (owner:X->nat).
Definition bucket v := nodup dec
   (filter (fun x=>accept x && (owner x =? v)) (map represent all)).
Definition number x := index dec x (bucket (owner x)).
Lemma bucket_member x v : In x (bucket v) <->
 (exists y,In y all /\ represent y=x) /\ accept x=true /\ owner x=v.
Proof.
 unfold bucket. rewrite nodup_In,filter_In,andb_true_iff,Nat.eqb_eq,in_map_iff.
 split.
 - intros [[y [A B]] U]. split;[exists y;auto|exact U].
 - intros [[y [A B]] U]. split;[exists y;auto|exact U].
Qed.
Lemma number_export x d (X0:In x all) (A:accept (represent x)=true) :
 let r:=represent x in
 number r<length (bucket (owner r)) /\ nth (number r) (bucket (owner r)) d=r.
Proof.
 cbn zeta. unfold number. apply index_spec,bucket_member.
 split;[exists x;auto|auto].
Qed.
Lemma number_import v i d (N:i<length (bucket v)) :
 let r:=nth i (bucket v) d in
 (exists y,In y all /\ represent y=r) /\ accept r=true /\ owner r=v /\ number r=i.
Proof.
 set (r:=nth i (bucket v) d).
 assert (R:In r (bucket v)) by (apply nth_In;exact N).
 destruct (proj1 (bucket_member _ _) R) as [H [A B]].
 split;auto. split;auto. split;auto.
 unfold number;rewrite B. exact (index_back dec d (NoDup_nodup _ _) N).
Qed.
End Buckets.

