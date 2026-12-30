(* Interoperability between the term-drag presentation and the
   graph equimorphisms and categorical objects of Sections 2 and 3. *)
From Coq Require Import List Arith Lia Sorting.Permutation.
Require Import Terms TermsForward Sharing Category.
Import ListNotations TermDrag NamedTrees.
Set Implicit Arguments.

Lemma tree_ok G t i (E:encoded G t i) : graph_ok G.
Proof.
 destruct E as (l&V&P&D&R). constructor; [exact D| |].
 - intros x y X Y. apply (Permutation_in y P).
   apply (Permutation_in y (proj1 (balance _) _ _ _ V)). right.
   apply in_flat_map. exists x. split; [exact (Permutation_in x (Permutation_sym P) X)|exact Y].
 - intros x a X L. exact (proj1 (proj1 (leaves _) _ _ _ V x a
       (Permutation_in x (Permutation_sym P) X) L)).
Qed.

Lemma covered ar G t i (E:encoded G t i) (A:ranked ar G) : covered_term ar G.
Proof.
 split;[exact (tree_ok E)|]. split;[exact A|]. exists i.
 pose proof (enc_in E) as I. pose proof (proj1 (heads_partition E)) as B.
 destruct E as (l&V&P&D&R). split;[exact I|]. split.
 - unfold roots. rewrite (R i I). unfold indicator. destruct in_dec; [reflexivity|].
   exfalso. apply n. now left.
 - intros v V0 N. split.
   + unfold roots. rewrite (R v V0). unfold indicator. destruct in_dec; [|reflexivity].
     simpl in i0. exfalso; intuition congruence.
   + destruct (Permutation_in v (Permutation_sym B) V0) as [K|M];[congruence|].
     apply in_flat_map in M as [j [J K]]. destruct (In_nth _ _ 0 K) as [k [X Y]].
     exists j,k. split; [split;assumption|exact Y].
Qed.
Corollary tree_object ar G t i (E:encoded G t i) (A:ranked ar G) : object ar G.
Proof. apply term_object. exact (covered E A). Qed.

(* Correspondence between traversal lists determines the vertex map. *)
Fixpoint count_tree (t:tree) : nat :=
 match t with spr _=>1 | op _ f=> S (count_kids f) end
with count_kids (f:forest) : nat :=
 match f with empty=>0 | join t f=>count_tree t+count_kids f end.

Lemma view_length A :
 (forall t i l, view A t i l -> length l=count_tree t) /\
 (forall f h l, views A f h l -> length l=count_kids f).
Proof. apply two_ind; simpl; intros; try rewrite length_app;congruence. Qed.

Lemma function_of_lists (l k:list nat) : NoDup l -> length l=length k ->
 exists f:nat->nat, map f l=k.
Proof.
 revert k. induction l as [|x l IH]; intros [|y k] N E; try discriminate.
 - exists (fun x=>x); reflexivity.
 - apply NoDup_cons_iff in N as [Q D].
   destruct (IH k D ltac:(simpl in E;lia)) as [f F].
   exists (fun i=>if Nat.eq_dec x i then y else f i).
   simpl. destruct (Nat.eq_dec x x); [|contradiction]. f_equal.
   rewrite <- F. apply map_ext_in. intros i I. destruct Nat.eq_dec; subst;tauto.
Qed.

Lemma injective_on (f:nat->nat) l :
 NoDup (map f l) -> forall x y, In x l -> In y l -> f x=f y -> x=y.
Proof.
 induction l as [|a l IH]; simpl; [tauto|].
 rewrite NoDup_cons_iff. intros [N D] x y [X|X] [Y|Y] E; subst;auto.
 - exfalso; apply N. rewrite E. now apply in_map.
 - exfalso; apply N. rewrite <- E. now apply in_map.
Qed.

Definition preserves (A B:cells) (f:nat->nat) l :=
 forall x, In x l -> mark A x=mark B (f x) /\ map f (sons A x)=sons B (f x).

Lemma align A B (f:nat->nat) :
 (forall t i l, view A t i l -> forall j k, view B t j k ->
   map f l=k -> f i=j /\ preserves A B f l) /\
 (forall a h l, views A a h l -> forall g k, views B a g k ->
   map f l=k -> map f h=g /\ preserves A B f l).
Proof.
 apply two_ind.
 - intros x i M S j k V E. inversion V; simpl in E. assert (f i=j) by congruence. subst j.
   split;[auto|]. intros y [<-|[]]. rewrite S;simpl;split;congruence.
 - intros a i g h l M S F IH j k V E. inversion V.
   simpl in E. rewrite <- H4 in E. injection E as U W.
   match goal with T:views B g _ _ |- _ => destruct (IH _ _ T W) as [X Y] end.
   split;[exact U|]. intros y [<-|I];[rewrite S; split;congruence|auto].
 - intros g k V E. inversion V;subst. split;[auto|]. intros x [].
 - intros t i l a h m V IH F JH g k T E.
   inversion T. rewrite <- H3 in E.
   assert (L:length l=length l0) by
       (rewrite (proj1 (view_length _) _ _ _ V), (proj1 (view_length _) _ _ _ H1); auto).
   destruct (@heads_split _ _ f l m l0 k0 E L) as [X Y].
   destruct (IH _ _ H1 (eq_sym X)) as [I P].
   destruct (JH _ _ H4 (eq_sym Y)) as [J Q].
   split; [simpl;congruence|]. intros x Z. apply in_app_iff in Z;destruct Z;auto.
Qed.







Lemma root_indicator f l i x :
 NoDup (map f l) -> In i l -> In x l -> indicator [i] x = indicator [f i] (f x).
Proof.
 intros D I X. unfold indicator. destruct (in_dec Nat.eq_dec x [i]),
    (in_dec Nat.eq_dec (f x) [f i]); auto; simpl in *.
 - exfalso; intuition congruence.
 - exfalso. apply n; left. apply (@injective_on f l D i x I X). tauto.
Qed.

Theorem align_heads G H t i j (V:encoded G t i) (W:encoded H t j) :
 exists f, equimorphism G H f /\ f i=j.
Proof.
 destruct V as (l&X&P&N&A), W as (k&Y&Q&D&B).
 assert (L:length l=length k) by
   (rewrite (proj1 (view_length _) _ _ _ X), (proj1 (view_length _) _ _ _ Y);auto).
 destruct (@function_of_lists l k (Permutation_NoDup (Permutation_sym P) N) L) as [f F].
 destruct (proj1 (align _ _ f) _ _ _ X _ _ Y F) as [E R].
 assert (M:Permutation (map f (verts G)) (verts H)).
 { eapply Permutation_trans;[apply Permutation_map;exact (Permutation_sym P)|]. now rewrite F. }
 exists f;split;[|exact E]. split;[exact M|].
 intros x I. destruct (R _ (Permutation_in _ (Permutation_sym P) I)) as [Z K].
 split; [exact Z|]. split;[|exact K].
 assert (T:live H (f x)) by (eapply Permutation_in;[exact M|apply in_map;auto]).
 unfold roots. rewrite (A _ I),(B _ T),<-E.
 eapply root_indicator;[exact (Permutation_NoDup (Permutation_sym M) D)| |exact I].
 exact (Permutation_in i P (contains X)).
Qed.
Theorem same_tree G H t i j :
 encoded G t i -> encoded H t j -> equimorphic G H.
Proof. intros V W. destruct (align_heads V W) as [f [E _]]. now exists f. Qed.

Lemma move A B f :
 (forall t i l, view A t i l -> preserves A B f l ->
    view B t (f i) (map f l)) /\
 (forall a h l, views A a h l -> preserves A B f l ->
    views B a (map f h) (map f l)).
Proof.
 apply two_ind.
 - intros a i M S E. destruct (E i (or_introl eq_refl)) as [X Y].
   simpl. constructor; [congruence|]. now rewrite <-Y,S.
 - intros a i g h l M S F IH E. destruct (E i (or_introl eq_refl)) as [X Y].
   simpl. apply branch with (h:=map f h); [congruence|congruence|].
   apply IH. intros x I. apply E. now right.
 - intros;constructor.
 - intros t i l g h k V IH F JH E. rewrite map_app. constructor.
   + apply IH. intros x I. apply E,in_app_iff;auto.
   + apply JH. intros x I. apply E,in_app_iff;auto.
Qed.

(* A target is a graph, in particular its list of vertices has no
   repetitions. The other well-formedness fields follow from the tree. *)
Theorem transport_tree G H f t i (V:encoded G t i) (E:equimorphism G H f)
 (D:NoDup (verts H)) : encoded H t (f i).
Proof.
 pose proof (enc_in V) as I.
 destruct V as (l&X&P&N&A), E as [Q R].
 exists (map f l). split.
 - apply (proj1 (move (shape G) (shape H) f));[exact X|].
   intros x J. destruct (R x (Permutation_in x P J)) as [K [_ Y]].
   split;assumption.
 - split;[eapply Permutation_trans;[apply Permutation_map;exact P|exact Q]|].
   split;[exact D|]. intros y Y.
   pose proof (Permutation_in y (Permutation_sym Q) Y) as J.
   apply in_map_iff in J as [x [<- K]].
   change (roots H (f x)=indicator [f i] (f x)). rewrite <- (proj1 (proj2 (R _ K))).
   unfold roots. rewrite (A _ K).
   exact (@root_indicator f (verts G) i x (Permutation_NoDup (Permutation_sym Q) D) I K).
Qed.



Lemma head_only G r s i j (E:encoded G r i) (F:encoded G s j) : i=j.
Proof.
 pose proof (enc_in E) as I. destruct E as (_l&_&_&_&X), F as (_k&_&_&_&Y).
 pose proof (eq_trans (eq_sym (X i I)) (Y i I)) as K.
 unfold indicator in K. destruct (in_dec Nat.eq_dec i [i]),(in_dec Nat.eq_dec i [j]);
    simpl in *;intuition congruence.
Qed.

Theorem chosen_encoding G H t i (E:encoded G t i) (O:graph_ok H) :
 equimorphic G H <-> exists j, encoded H t j.
Proof.
 split.
 - intros [f F]. exists (f i). exact (transport_tree E F (once O)).
 - intros [j T]. exact (same_tree E T).
Qed.

Theorem equimorphic_iff G H r s i j
 (E:encoded G r i) (F:encoded H s j) : equimorphic G H <-> r=s.
Proof.
 split.
 - intro A. destruct (proj1 (chosen_encoding E (tree_ok F)) A) as [k K].
   rewrite (head_only K F) in K. exact (unique_read K F).
 - intros ->. exact (same_tree E F).
Qed.

Theorem encoding_exists t : exists G i, encoded G t i.
Proof.
 destruct (proj1 allocate t 0) as (A&i&k&V).
 exists (NamedTrees.graph A [i] (seq 0 k)),i.
 apply unit_tree; [exact V|apply seq_NoDup].
Qed.

(* The same result holds for endpoint presentations chosen independently
   of the board construction. Only their equimorphism classes matter. *)
Definition endpoint_step l r (G H:Sharing.graph) :=
 exists s t (P Q:Sharing.graph) i j,
   encoded P s i /\ encoded Q t j /\ equimorphic P G /\ equimorphic Q H /\
   graph_step l r s t.

Theorem endpoint_correspondence l r G H s t i j
 (L:good_rule l r) (E:encoded G s i) (F:encoded H t j) :
 term_step l r s t <-> endpoint_step l r G H.
Proof.
 split.
 - intro X. exists s,t,G,H,i,j. split;[auto|]. split;[auto|].
   split;[exact (same_tree E E)|]. split;[exact (same_tree F F)|].
   exact (theorem93_direct L X).
 - intros (a&b&P&Q&x&y&A&B&X&Y&S).
   rewrite (proj1 (equimorphic_iff A E) X), (proj1 (equimorphic_iff B F) Y) in S.
   exact (lemma94_direct L S).
Qed.
