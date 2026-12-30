(* Finite comparison families for Definition 88 and the ensuing test.
   A private parameter is identified by a copy and variable. Its actual
   encoding in a fresh alphabet is a separate realization problem. *)
From Coq Require Import List Arith Lia Bool.
Require Import Sharing Covers ChurchRosser Indexed Interface Frames.
Import ListNotations.
Set Implicit Arguments.
Fixpoint multiple (q:nat->nat) (l:list nat) :=
 match l with []=>1 | i::r=>q i * multiple q r end.
Lemma multiple_positive q l :
 (forall i, In i l -> 0<q i) -> 0<multiple q l.
Proof.
 induction l as [|i r IH];simpl;intros F;auto.
 apply Nat.mul_pos_pos;auto.
Qed.
Lemma multiple_groups q i l : In i l -> exists k, multiple q l=k * q i.
Proof.
 induction l as [|j r IH]; simpl; [tauto|].
 intros [->|I];[exists (multiple q r); apply Nat.mul_comm|].
 destruct (IH I) as [k K]. exists (q j * k). now rewrite K,Nat.mul_assoc.
Qed.
Lemma cut_groups (q:nat->nat) l (H:forall i,In i l->0<q i) :
 exists M, 0<M /\ forall i,In i l -> exists k,0<k /\ M=k*q i.
Proof.
 exists (multiple q l). pose proof (multiple_positive q l H) as J. split;auto.
 intros i I. destruct (multiple_groups q i l I) as [k K].
 exists k;split;auto. destruct k;[simpl in K;lia|lia].
Qed.

Record trial := {
 sample : experiment;
 deleted : nat->bool;
 (* None leaves no roots. Some (n,k) retains k roots at position n. *)
 reserve : nat -> option (nat*nat);
 (* None denotes a private parameter if this label has incoming edges. *)
 destination : nat -> nat -> option nat
}.
Definition survives (D:named) t n :=
 exists x,rooted D x /\ name D x=n /\
    match label D x with inl _=>True | inr a=>deleted t a=false end.
Definition allowed (D:named) t c :=
 match reserve t c with
 | None=>True
 | Some (n,k)=> In n (pos (sample t)) /\
    exists x,rooted D x /\ name D x=n /\ 1<=k<=roots D x
 end.
Definition regular (D:named) (q:nat->nat) t c :=
 match reserve t c with
 | None=>True
 | Some (n,k)=> k=q n \/ exists x,rooted D x /\ name D x=n /\ k=roots D x
 end.
Definition unit_limit t (q:nat->nat) l :=
 forall i c d k j, In c l -> In d l -> q i=1 ->
 reserve t c=Some (i,k) -> reserve t d=Some (i,j) -> 1<k -> 1<j -> c=d.
Definition touched D t c i :=
 (exists k,reserve t c=Some (i,k)) \/
 (exists a,deleted t a=true /\ positive D a /\ destination t c a=Some i).
Record family (D:named) (q:nat->nat) t : Prop := {
 position_set : forall n,In n (pos (sample t)) <-> survives D t n;
 distinct_positions : NoDup (pos (sample t));
 required_deletion : forall a,occurs D a -> deleted t a=false ->
    exists x,rooted D x /\ label D x=inr a;
 permitted : forall c,In c (universe (sample t)) -> allowed D t c;
 selected : forall c, In c (eligible (sample t)) -> regular D q t c;
 target_live : forall c a i, In c (universe (sample t)) -> deleted t a=true ->
    positive D a -> destination t c a=Some i -> In i (pos (sample t));
 cover_test : forall c i,In c (universe (sample t)) -> In i (pos (sample t)) ->
    (hits (sample t) c i=true <-> touched D t c i);
 at_most_one : unit_limit t q (universe (sample t))
}.
Lemma unit_subfamily t q l r : incl l r -> unit_limit t q r -> unit_limit t q l.
Proof. unfold unit_limit;intros I H i c d k j U V;apply H;auto. Qed.
Definition passes (D:named) q t :=
 let e:=sample t in
 let valid_sub := fun l=>incl l (universe e) /\ NoDup l /\ unit_limit t q l in
 match pos e with
 | []=>forall c,In c (universe e) -> converts (change e) [c]
 | _=>forall l,valid_sub l -> (forall c,In c l -> regular D q t c) ->
    minimal (pos e) (hits e) l -> length l<=length (pos e) ->
    converts (change e) l /\
    forall a, valid_sub (a::l) -> allowed D t a ->
       length (a::l)<=S (length (pos e)) -> converts (change e) (a::l)
 end.
Lemma test_restriction D q t (F:family D q t) (U:usable (sample t)) :
 passes D q t -> tiny (sample t).
Proof.
 unfold passes,tiny. destruct (pos (sample t));auto.
 intros H b I N M L. destruct U as [_ [_ [Y _]]].
 assert (J:incl b (universe (sample t))) by (eapply incl_tran;eauto).
 destruct (H b (conj J (conj N (unit_subfamily J (at_most_one F))))
     (fun c X=>selected F c (I c X)) M L) as [A B].
 split;auto. intros a X Z R. apply B.
 assert (K:incl (a::b) (universe (sample t))) by (apply incl_cons;auto).
 split;auto. split;[constructor;auto|eapply unit_subfamily;[exact K|apply (at_most_one F)]].
 exact (permitted F a X). exact R.
Qed.

(* The test family is chosen after a single group size assignment q.
   [realizes] specifies actual copy presentations and allowed changes. *)
Definition trials (realizes:named->named->trial->Prop) D E q e :=
 exists t,sample t=e /\ family D q t /\ usable e /\ realizes D E t.
Definition passes_all (realizes:named->named->trial->Prop) D E :=
 face D E /\ exists q,groups D q /\ forall t,
    family D q t -> usable (sample t) -> realizes D E t -> passes D q t.
Lemma all_tests realizes D E : passes_all realizes D E ->
 tested face groups (trials realizes) D E.
Proof.
 intros [F [q [G H]]]. split;auto. exists q;split;auto.
 intros e [t [<- [B [U V]]]]. exact (test_restriction B U (H _ B U V)).
Qed.
Definition test_presentation (eqns rules:Rel named) realizes :=
 forall D E,eqns D E -> passes_all realizes D E \/
 convert (named_steps (fun x y=>rules x y /\ passes_all realizes x y)) D E.
Lemma convert_weaken {A:Type} (R T:Rel A) (K:forall x y,R x y -> T x y) x y :
 convert R x y -> convert T x y.
Proof.
 induction 1;[constructor|]. eapply go;[|exact IHpath]. destruct H;[left|right];apply K;auto.
Qed.
Theorem conditional89 (eqns rules:Rel named) realizes :
 composition_obligation -> cut_obligation rules (trials realizes) ->
 modulo_confluence renaming indexed plug rules ->
 test_presentation eqns rules realizes ->
 (forall l r,rules l r -> generated eqns l r) ->
 forall D E,generated eqns D E <-> named_joins rules D E.
Proof.
 intros A B C P R. apply (named_completeness A B C);auto.
 intros x y H. destruct (P _ _ H) as [T|T];[left;now apply all_tests|right].
 eapply convert_weaken;[|exact T]. intros U V [L|[l [r [a [b [[W F] K]]]]]];[left;auto|].
 right. exists l,r,a,b. split;auto. split;auto. apply all_tests;auto.
Qed.
