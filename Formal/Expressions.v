(* Actual expression syntax for Theorem 69. The disjointness requirement
   is checked on all leaves, even those consumed by a product. *)
From Coq Require Import List Arith Lia Bool.
Require Import Wiring Atoms Sharing Sums Product.
Import ListNotations.
Set Implicit Arguments.
Inductive expression :=
 | zero
 | atom (A:Drag)
 | plus (x y:expression)
 | times (x:expression) (W:Board) (y:expression).
Fixpoint leaves e : list Drag :=
 match e with zero=>[] | atom A=>[A] | plus x y | times x _ y=>leaves x++leaves y end.
Fixpoint separated e : Prop :=
 match e with
 | zero | atom _=>True
 | plus x y | times x _ y=> separated x /\ separated y /\
    (forall A B,In A (leaves x) -> In B (leaves y) -> apart A B)
 end.
Inductive value (ar:nat->nat) : expression -> Drag -> Prop :=
 | empty_value D : Good ar D -> names D=[] -> value ar zero D
 | atom_value A : Good ar A -> atomic A (live A) -> value ar (atom A) A
 | sum_value x y A B D : value ar x A -> value ar y B -> Good ar D ->
    union A B D -> value ar (plus x y) D
 | product_value x y A B S W D : value ar x A -> value ar y B -> Good ar S ->
    union A B S -> coherent S W -> crossing A B W -> valid S W ->
    Good ar D -> same_data (output S W) D -> value ar (times x W y) D.
Lemma atoms_only ar e D (V:value ar e D) : forall A,In A (leaves e) -> atomic A (live A).
Proof.
 induction V;intros T I;simpl in I.
 - contradiction.
 - destruct I as [<-|[]];auto.
 - apply in_app_iff in I;destruct I;auto.
 - apply in_app_iff in I;destruct I;auto.
Qed.
Definition key_dec : forall i j:Key,{i=j}+{i<>j}.
Proof. decide equality;apply Nat.eq_dec. Defined.
Definition part_dec g (i:Key) x : {part_of g i x}+{~part_of g i x}.
Proof.
 destruct i as [u|z];simpl.
 - destruct (in_dec Nat.eq_dec u (names g));[|right;tauto].
   unfold internal. destruct (lbl g u) eqn:L.
   + destruct (Nat.eq_dec x u),(in_dec Nat.eq_dec x (exits g u));first [right;tauto|left;split;auto;split;[eauto|auto]].
   + right;intros [_ [[f J] _]];discriminate.
 - destruct (in_dec Nat.eq_dec x (names g)),(tag_eq (lbl g x) (inr z)),(in_dec Nat.eq_dec x (heads g));tauto.
Defined.
Section Pieces.
Context {ar:nat->nat} {g:Drag}.
Variable G:Good ar g.
Variable P:partitioned g.
Definition selected_by (l:list Key) x :=
 existsb (fun i=>if part_dec g i x then true else false) l.
Definition chunk l := mkDrag (filter (selected_by l) (names g)) (lbl g) (exits g) (Wiring.roots g).
Lemma chosen l x : selected_by l x=true <-> exists i,In i l /\ part_of g i x.
Proof.
 unfold selected_by. rewrite existsb_exists. split;intros [i [I Y]];exists i;split;auto;
 destruct (part_dec g i x);auto;contradiction || discriminate.
Qed.
Lemma chunk_in l x : live (chunk l) x <-> exists i,In i l /\ part_of g i x.
Proof.
 unfold live,verts;cbn [chunk names]. rewrite filter_In,chosen.
 split;[tauto|]. intros H;split;auto. destruct H as [i [_ X]]. exact (name_in G i x X).
Qed.
Lemma chunk_good l : Good ar (chunk l).
Proof.
 constructor.
 - apply NoDup_filter;apply (unique G).
 - intros x X. apply (shape G). apply filter_In in X;tauto.
 - intros x y X Y;apply chunk_in. apply chunk_in in X. destruct X as [i [I T]].
   exists i;split;auto. exact (proj1 (proj2 (proj2 P)) i x y T Y).
Qed.
Lemma chunk_part l : part (chunk l) g.
Proof.
 intros x X. pose proof X as U. apply chunk_in in U. destruct U as [i [I T]].
 split;[exact (name_in G i x T)|]. split;[reflexivity|]. split;[reflexivity|].
 unfold deg. f_equal. rewrite !pred_sum. unfold verts at 1. cbn [chunk names].
 rewrite vsum_filter. apply vsum_ext. intros y Y.
 destruct (selected_by l y) eqn:V;[reflexivity|]. symmetry;apply count_occ_not_In.
 intros J. destruct (proj1 (proj1 P y) Y) as [j [_ H]].
 pose proof (proj1 (proj2 (proj2 P)) j y x H J) as K.
 pose proof (proj1 (proj2 (proj2 (proj2 P))) i j x T K) as E. subst j.
 assert (selected_by l y=true) by (apply chosen;exists i;auto). congruence.
Qed.
Lemma chunk_one i x : live (chunk [i]) x <-> part_of g i x.
Proof.
 rewrite chunk_in. split;[intros [j [[<-|[]] H]];auto|intro H;exists i;simpl;auto].
Qed.
Lemma atomic_chunk i x (H:part_of g i x) : atomic (chunk [i]) (live (chunk [i])).
Proof.
 destruct (proj1 (proj2 P) i x H) as [[u [U [I [K [N A]]]]]|[v [[z Z] L]]].
 - left;exists u. split;[apply chunk_one,K;auto|]. split;auto. split.
   + intros y;rewrite chunk_one;apply K.
   + split;[exact N|exact A].
 - right;exists v. split;[exists z;apply chunk_one;auto|].
   intros y Y. apply chunk_one in Y. destruct (L _ Y) as [T [E J]].
   split;[exact T|]. split;[exact E|].
   intros F;apply J. apply in_flat_map in F. destruct F as [u [U K]].
   apply in_flat_map. exists u. split;[apply (chunk_part [i] u U)|exact K].
Qed.
Lemma chunk_disjoint i l (N:~In i l) : apart (chunk [i]) (chunk l).
Proof.
 split.
 - intros x X Y. apply chunk_one in X. apply chunk_in in Y. destruct Y as [j [I Y]].
   rewrite (proj1 (proj2 (proj2 (proj2 P))) i j x X Y) in N. contradiction.
 - intros x y z X Y A B. apply chunk_one in X. apply chunk_in in Y. destruct Y as [j [I Y]].
   rewrite (proj2 (proj2 (proj2 (proj2 P))) i j x y z X Y A B) in N. contradiction.
Qed.
Lemma combine i l : union (chunk [i]) (chunk l) (chunk (i::l)).
Proof.
 assert (J:forall x,live (chunk (i::l)) x <-> live (chunk [i]) x \/ live (chunk l) x).
 { intro x. rewrite chunk_one,!chunk_in. split.
   - intros [j [[<-|I] H]];[auto|right;exists j;auto].
   - intros [H|[j [I H]]];[exists i|exists j];simpl;auto. }
 split;[|split;[|exact J]];eapply part_inside;[apply chunk_part|apply chunk_part|intros;apply J;auto|apply chunk_part|apply chunk_part|intros;apply J;auto].
Qed.
Lemma smaller_apart A B D E (I:part A D) (J:part B E) (K:apart D E) : apart A B.
Proof.
 split.
 - intros x X Y. exact (proj1 K x (proj1 (I x X)) (proj1 (J x Y))).
 - intros x y z X Y. destruct (I _ X) as [U [L _]],(J _ Y) as [V [R _]].
   unfold label in L,R. rewrite L,R. exact (proj2 K x y z U V).
Qed.
Lemma iterated_sum l (N:NoDup l) (F:forall i, In i l -> exists x,part_of g i x) :
 exists e, value ar e (chunk l) /\ separated e /\ forall A,In A (leaves e) -> part A (chunk l).
Proof.
 induction N as [|i l N U IH].
 - exists zero. split.
   + apply empty_value;[apply chunk_good|]. unfold chunk;simpl. induction (names g);simpl;auto.
   + split;[exact I|intros A []].
 - destruct (IH (fun j J=>F j (or_intror J))) as [e [V [S B]]].
   destruct (F i (or_introl eq_refl)) as [x X].
   exists (plus (atom (chunk [i])) e). destruct (combine i l) as [Y [Z M]]. split.
   + eapply sum_value;[apply atom_value;[apply chunk_good|exact (atomic_chunk i x X)]|exact V|apply chunk_good|now apply combine].
   + split.
     * split;[exact I|]. split;auto. intros A C [<-|[]] J.
       exact (smaller_apart (self_part _) (B _ J) (chunk_disjoint i l N)).
     * intros A [<-|J];[exact Y|exact (part_chain (B _ J) Z)].
Qed.
Definition occupied i := existsb (fun x=>if part_dec g i x then true else false) (names g).
Definition keys := filter occupied (nodup key_dec (atom_keys g)).
Lemma keys_spec i : In i keys <-> In i (atom_keys g) /\ exists x,part_of g i x.
Proof.
 unfold keys,occupied. rewrite filter_In,nodup_In,existsb_exists. split.
 - intros [I [x [U V]]];split;auto. exists x. destruct (part_dec g i x);auto;discriminate.
 - intros [I [x X]];split;auto. exists x;split;[exact (name_in G i x X)|]. destruct (part_dec g i x);tauto.
Qed.
Lemma all_chunks : chunk keys=g.
Proof.
 assert (K:forall x,In x (names g) -> selected_by keys x=true).
 { intros x X. apply chosen. destruct (proj1 (proj1 P x) X) as [i [I Y]].
   exists i;split;auto. apply keys_spec;split;auto. exists x;auto. }
 assert (J:filter (selected_by keys) (names g)=names g).
 { revert K. generalize (names g) as l. induction l as [|x l IH];simpl;auto.
   intros K. rewrite K;auto. f_equal. apply IH;intros;apply K;auto. }
 unfold chunk. rewrite J. destruct g;reflexivity.
Qed.
Theorem expression_sum :
 exists e,value ar e g /\ separated e /\ forall A,In A (leaves e) -> part A g.
Proof.
 pose proof (@iterated_sum keys (NoDup_filter _ (NoDup_nodup _ _))
     (fun i I=>proj2 (proj1 (keys_spec i) I))) as W. now rewrite all_chunks in W.
Qed.
End Pieces.

Theorem theorem69 ar D (O:Good ar D) :
 exists e, separated e /\ (forall A,In A (leaves e) -> atomic A (live A)) /\ value ar e D.
Proof.
 destruct (atomic_decomposition O) as
   (A & B & S & W & a & b & s & X & Y & [N [U [R T]]] & C & P & V & I).
 destruct (expression_sum a X) as [e [E [E1 E2]]],(expression_sum b Y) as [f [F [F1 F2]]].
 assert (Z:value ar (times e W f) D).
 { eapply product_value;[exact E|exact F|exact s| | |exact C|exact V|exact O|].
   - exact (union_disjoint (wf_from_signature a) (wf_from_signature b)
        (wf_from_signature s) U (proj1 N) R T).
   - exact (private_coherent (wf_from_signature s) V P).
   - now apply data_same. }
 exists (times e W f);split.
 - split;auto. split;auto. intros L K J H.
   exact (smaller_apart (E2 _ J) (F2 _ H) N).
 - split;[exact (atoms_only Z)|auto].
Qed.
