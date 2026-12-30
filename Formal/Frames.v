(* The frame argument of Lemma 91. Frame indices are zero based.
   An address is either a surviving input position (inl) or an outside
   vertex (inr). Coordinates of the two presentations may be unrelated. *)
From Coq Require Import List Arith Lia.
Require Import Sharing ChurchRosser Indexed Interface.
Set Implicit Arguments.
Definition address := (nat+nat)%type.
Record plan := {
 count : nat;
 nonempty : 0<count;
 remove_label : nat -> bool;
 outside : nat->nat->Prop;
 mark : nat -> nat -> nat+nat;
 successors : nat -> nat -> list address;
 redirect : nat -> nat -> address;
 (* A root name selects one address and the retained multiplicity.
    Only the first frame has roots. *)
 register : nat -> option (address * nat)
}.
Definition retained (f:plan) (a:nat+nat) :=
 match a with inl _=>true | inr b=>negb (remove_label f b) end.
Definition valid_address f (D:named) i (a:address) :=
 match a with
 | inl n => exists x, rooted D x /\ name D x=n /\ retained f (label D x)=true
 | inr y => outside f i y
 end.
Record chart := {
 copy : nat -> nat -> nat;
 extra : nat -> nat -> nat;
 owner : nat -> nat
}.
Definition locate (c:chart) i (a:address) :=
 match a with inl n=>copy c i (owner c n) | inr z=>extra c i z end.
Definition route f (D:named) c i x :=
 match label D x with
 | inl _=>copy c i x
 | inr a=>if remove_label f a then locate c i (redirect f i a) else copy c i x
 end.
Record renders f (D P:named) c : Prop := {
 owner_ok : forall x, rooted D x -> owner c (name D x)=x;
 used : forall i a, i<count f -> positive D a -> remove_label f a=true ->
    valid_address f D i (redirect f i a);
 inside_data : forall i x, i<count f -> live D x -> retained f (label D x)=true ->
    live P (copy c i x) /\ label P (copy c i x)=label D x /\
    args P (copy c i x)=map (route f D c i) (args D x);
 outside_data : forall i z, i<count f -> outside f i z ->
    live P (extra c i z) /\ label P (extra c i z)=mark f i z /\
    args P (extra c i z)=map (locate c i) (successors f i z) /\
    forall a,In a (successors f i z) -> valid_address f D i a;
 exhaustive : forall u,live P u -> exists i, i<count f /\
    ((exists x,live D x /\ retained f (label D x)=true /\ copy c i x=u) \/
     (exists z,outside f i z /\ extra c i z=u));
 root_out : forall u,rooted P u -> exists a,register f (name P u)=Some (a,roots P u) /\
      locate c 0 a=u;
 root_in : forall n a k,register f n=Some (a,k) ->
      valid_address f D 0 a /\ rooted P (locate c 0 a) /\
      name P (locate c 0 a)=n /\ roots P (locate c 0 a)=k
}.
Section Pair.
Context {f:plan} {D E P Q:named} {c d:chart}.
Variable A:renders f D P c.
Variable B:renders f E Q d.
Variable S:indexed D E.
Definition paired_image u v :=
 exists i, i<count f /\
 ((exists x y,bisim D E x y /\ retained f (label D x)=true /\
    copy c i x=u /\ copy d i y=v) \/
  (exists z,outside f i z /\ extra c i z=u /\ extra d i z=v)).
Lemma address_pair i a : i<count f -> valid_address f D i a ->
 paired_image (locate c i a) (locate d i a).
Proof.
 intros I X. exists i;split;auto. destruct a as [n|z];simpl in *.
 - destruct X as [x [U [<- K]]]. destruct (proj1 (proj1 (proj2 S)) _ U) as [y M].
   destruct M as [U' [V [N R]]].
   left. exists x,y. split;[apply (proj2 (proj2 S));unfold mates;auto|].
   rewrite (owner_ok A U), N, (owner_ok B V);auto.
 - right;exists z;auto.
Qed.
Lemma route_pair i x y : i<count f -> incoming D x -> bisim D E x y ->
 paired_image (route f D c i x) (route f E d i y).
Proof.
 intros I X L. destruct (bisim_step L) as [_ [_ [Z _]]].
 unfold route. rewrite <- Z. destruct (label D x) as [b|a] eqn:H.
 - exists i. split;auto. left. exists x,y. rewrite H;auto.
 - destruct (remove_label f a) eqn:K.
   + apply address_pair;auto. apply (used A);auto. exists x;auto.
   + exists i. split;auto. left. exists x,y. rewrite H. unfold retained;rewrite K;auto.
Qed.
Lemma project_pairs (r:relation) (g h:nat->nat) l k :
 (forall x y,In x l -> r x y -> paired_image (g x) (h y)) ->
 Forall2 r l k -> Forall2 paired_image (map g l) (map h k).
Proof.
 intros H W. induction W;simpl;constructor; [apply H;simpl;auto|].
 apply IHW; intros;apply H;simpl;auto.
Qed.
Lemma images_sim : simulation P Q paired_image.
Proof.
 intros u v [i [I [[x [y [R [T [<- <-]]]]]|[z [Z [<- <-]]]]]].
 - destruct (bisim_step R) as [X [Y [L H]]].
   destruct (inside_data A x I X T) as [U [K J]].
   rewrite L in T. destruct (inside_data B y I Y T) as [V [K' J']].
   split;auto. split;auto. split;[congruence|]. rewrite J,J'.
   eapply project_pairs;[|exact H]. intros p q W F. apply route_pair;auto.
   apply in_flat_map;exists x;auto.
 - destruct (outside_data A z I Z) as [U [K [J Y]]].
   destruct (outside_data B z I Z) as [V [K' [J' _]]].
   split;auto. split;auto. split;[congruence|]. rewrite J,J'.
   revert Y. generalize (successors f i z). intros l Y0.
   induction l;simpl;constructor;[apply address_pair;auto;apply Y0;simpl;auto|].
   apply IHl; intros;apply Y0;simpl;auto.
Qed.
End Pair.
Section Images.
Context {f:plan} {D E P Q:named} {c d:chart}.
Variable A:renders f D P c.
Variable B:renders f E Q d.
Variable S:indexed D E.
Lemma cover_images u : live P u -> exists v,bisim P Q u v.
Proof.
 intro U. destruct (exhaustive A u U) as [i [I [[x [X [T <-]]]|[z [Z <-]]]]].
 - destruct (proj1 (proj1 S) _ X) as [y W].
   exists (copy d i y). eexists. split;[exact (images_sim A B S)|].
   exists i. split;auto. left. exists x,y;auto.
 - exists (extra d i z). eexists. split;[exact (images_sim A B S)|].
   exists i. split;auto. right. exists z;auto.
Qed.
Lemma cover_fibres u : rooted P u -> exists v,mates P Q u v.
Proof.
 intros U. destruct (root_out A U) as [a [T Y]].
 destruct (root_in B _ T) as [_ [V [N R]]].
 exists (locate d 0 a). unfold mates. split;auto.
Qed.
Lemma fibre_value u v : mates P Q u v -> bisim P Q u v.
Proof.
 intros [U [V [N M]]]. destruct (root_out A U) as [a [T Y]].
 destruct (root_out B V) as [b [H Z]]. rewrite <-N,<-M,T in H. inversion H;subst b.
 eexists;split;[exact (images_sim A B S)|].
 rewrite <-Y,<-Z. apply (address_pair A B S a (nonempty f)).
 exact (proj1 (root_in A _ T)).
Qed.
End Images.
Theorem frames_preserve f D E P Q c d :
 renders f D P c -> renders f E Q d -> indexed D E -> indexed P Q.
Proof.
 intros A B S. split.
 - split;[exact (cover_images A B S)|].
   intros v V. destruct (cover_images B A (named_sym S) v V);eauto using bisim_sym.
 - split;[|exact (fibre_value A B S)]. split;[exact (cover_fibres A B)|].
   intros v V. destruct (cover_fibres B A V);eauto using mate_rev.
Qed.

(* Support includes edges from outside and redirections with nonzero
   demand. Only the old positions need such a witness. *)
Definition witness_at (f:plan) D n :=
 exists i,i<count f /\
   ((exists z, outside f i z /\ In (inl n) (successors f i z)) \/
    (exists a, remove_label f a=true /\ positive D a /\ redirect f i a=inl n)).
Definition kept_all f n m := exists k,register f k=Some (inl n,m).
Definition supported f (D:named) :=
 forall x,rooted D x -> retained f (label D x)=true ->
     kept_all f (name D x) (roots D x) \/ witness_at f D (name D x).
Lemma retained_pair f D E x y (A:face D E) (M:mates D E x y) :
 retained f (label D x)=retained f (label E y).
Proof.
 pose proof (proj2 (proj2 (proj2 A)) x y M) as H.
 destruct (label D x) as [a|a],(label E y) as [b|b];auto.
 - specialize (H b). intuition discriminate.
 - specialize (H a). intuition discriminate.
 - specialize (H a). assert (b=a) by (injection (proj1 H eq_refl);auto).
   congruence.
Qed.
Lemma support_transfer f D E : face D E -> supported f D -> supported f E.
Proof.
 intros F S y Y K. destruct (proj2 (proj1 F) y Y) as [x M].
 rewrite <- (retained_pair f F M) in K. specialize (S _ (proj1 M) K).
 destruct M as [_ [_ [N R]]]. rewrite <-N,<-R. destruct S as [H|[i [I [A|[a [L [P W]]]]]]];auto.
 - right;exists i;auto.
 - right;exists i;split;auto. right;exists a. rewrite <- (proj1 (proj2 (proj2 F)) a);auto.
Qed.

(* Real inputs use disjoint coordinates for the separate copies. *)
Definition embeds f D c :=
 let exists_at := fun i (a:address) =>
   i<count f /\ match a with inl x=>live D x /\ retained f (label D x)=true
                         | inr z=>outside f i z end in
 let loc := fun i (a:address) =>
   match a with inl x=>copy c i x | inr z=>extra c i z end in
 forall i j a b, exists_at i a -> exists_at j b ->
    loc i a = loc j b -> i=j /\ a=b.
Definition limits f (D:named) :=
 forall n i k,register f n=Some (inl i,k) ->
 exists x, rooted D x /\ name D x=i /\ k<=roots D x.
Definition drawn f D P := exists c, renders f D P c /\ embeds f D c /\ limits f D.
Definition available f D :=
 forall E, face D E -> exists Q, drawn f E Q.
(* Quantify over lists for which a drawing exists on this whole
   interface. This condition supplies the intermediate presentation. *)
Inductive framed (D E:named) : named->named->Prop :=
| unchanged : framed D E D E
| drawing f P Q : face D E -> supported f D -> available f D ->
      drawn f D P -> drawn f E Q -> framed D E P Q.
Lemma frame_back D E P Q : framed D E P Q -> framed E D Q P.
Proof.
 intros H;destruct H as [|f P Q F S A U V];[constructor|].
 eapply drawing; [apply face_rev;exact F|eapply support_transfer;eauto| |exact V|exact U].
 intros X X1. apply A. eapply face_chain;eauto.
Qed.
Lemma frame_interpolate D E K P R : face D E -> face E K -> framed D K P R ->
 exists Q, framed D E P Q /\ framed E K Q R.
Proof.
 intros F T H;destruct H as [|f P R L S A U V].
 - exists E;split;constructor.
 - destruct (A _ F) as [Q W]. exists Q. split.
   + eapply drawing; eauto.
   + eapply drawing; [exact T|exact (support_transfer F S)| |exact W|exact V].
     intros X X1. apply A. exact (face_chain F X1).
Qed.
Lemma frame_indexed D E P Q : indexed D E -> framed D E P Q -> indexed P Q.
Proof.
 intros S H;destruct H as [|f P Q _ _ _ [c [A _]] [d [B _]]];auto.
 eapply frames_preserve;eauto.
Qed.

(* The first construction must realize composite frames for arbitrary
   compatible products. The second must build an experiment from the
   cut groups and reattach the outside graph through a conversion. *)
Definition composition_obligation :=
 forall D E P Q X Y,face D E -> plug D E P Q -> framed P Q X Y ->
 exists U V,framed D E U V /\ indexed X U /\ indexed Y V.
Definition groups (D:named) (q:nat->nat) :=
 forall x,rooted D x -> 1<=q (name D x)<=roots D x.
Definition cut_obligation rules (tests:named->named->(nat->nat)->experiment->Prop) :=
 forall D E U V q,face D E -> framed D E U V -> groups D q ->
 exists e, tests D E q e /\ usable e /\ inhabited (realization renaming indexed plug rules e U V).
Theorem named_completeness eqns rules tests :
 composition_obligation -> cut_obligation rules tests ->
 modulo_confluence renaming indexed plug rules ->
 presents renaming indexed plug eqns rules face groups tests ->
 (forall l r,rules l r -> generated eqns l r) ->
 forall D E,generated eqns D E <-> named_joins rules D E.
Proof.
 intros Comp Cut C Pres L. apply (@theorem89_transfer named renaming indexed plug eqns rules face framed groups tests); [|exact C|exact Pres|exact L].
 constructor.
 - exact face_self.
 - exact face_rev.
 - exact face_chain.
 - exact share_face.
 - exact rename_index.
 - exact named_refl.
 - exact named_sym.
 - exact interface_products.
 - intros. constructor.
 - exact frame_back.
 - exact frame_interpolate.
 - exact frame_indexed.
 - exact Comp.
 - exact Cut.
Qed.
