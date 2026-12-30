(* Independent context copies in the term correspondence. *)
From Coq Require Import List Arith Sorting.Permutation.
Require Import Sharing Terms TermsForward TreeIso Transport.
Import TermDrag NamedTrees.
Set Implicit Arguments.

Definition static (P C G:W.Drag) :=
 W.union_data P C G /\ Sg.graph_ok G /\
 (forall x, In x (W.names P) -> ~In x (W.names C)) /\
 (forall x, In x (W.names P) -> W.roots G x = W.roots P x) /\
 (forall x, In x (W.names C) -> W.roots G x = W.roots C x).

Definition fresh_data P Q C D G H k :=
 exists E U V i j f g, graph_ok E /\ static P E U /\ static Q E V /\
 equimorphism C E i /\ equimorphism D E j /\ equimorphism G U f /\ equimorphism H V g /\
 (forall x,live P x -> f x=x) /\ (forall x,live Q x -> g x=x) /\
 (forall x,live C x -> f x=i x) /\ (forall x,live D x -> g x=j x) /\
 (forall x,live C x -> i x=j (k x)).


Definition choose_fresh :=
 forall P Q C D G H k, graph_ok P -> graph_ok Q -> graph_ok C -> graph_ok D ->
   graph_ok G -> graph_ok H -> equimorphism C D k ->
   static P C G -> static Q D H -> fresh_data P Q C D G H k.

(* Endpoints are arbitrary named representatives. The root-map has
   singleton domain, hence the total constant j realizes it on all its
   actual arguments. The extension clause directs all context wires to i. *)
Definition independent_step l r (X Y:Sharing.graph) :=
 exists d P Q C D G H k w w' i j,
   specializes l r d /\ graph_ok C /\ graph_ok D /\
   encoded P (inst d l) i /\ encoded Q (inst d r) j /\
   (forall x, live P x -> ~live Q x) /\
   product_data G C P w i /\ product_data H D Q w' j /\
   compatible_context P Q C D w w' k (fun _=>j) /\
   equimorphic X (output G w) /\ equimorphic Y (output H w').

Lemma preimage_live C E i (M:equimorphism C E i) y :
 live E y -> exists x,live C x /\ i x=y.
Proof.
 intro Y. pose proof (Permutation_in _ (Permutation_sym (proj1 M)) Y) as K.
 apply in_map_iff in K. destruct K as [x [X P]]. eauto.
Qed.

Lemma static_of G C P w i : product_data G C P w i -> static P C G.
Proof. unfold product_data,static. tauto. Qed.
Lemma valid_of G C P w i : product_data G C P w i -> W.valid G w.
Proof. unfold product_data. tauto. Qed.
Lemma static_ok P C G : static P C G -> graph_ok G.
Proof. unfold static. tauto. Qed.
Lemma at_pattern P C G E U i f w
 (X:static P C G) (Y:static P E U) (F:equimorphism G U f)
 (K:forall x,live P x -> f x=x)
 (I:equimorphism C E i) (L:forall x,live C x -> f x=i x) :
 forall x,live P x -> rebased U G f w x=option_map f (w x).
Proof.
 intros x A. rewrite <- (K _ A) at 1. apply Transport.first;[exact (static_ok Y)|exact F|].
 apply (W.either_side (proj1 X));auto.
Qed.
Lemma at_context P C G E U i f w
 (X:static P C G) (Y:static P E U) (F:equimorphism G U f)
 (L:forall x,live C x -> f x=i x) :
 forall x,live C x -> rebased U G f w (i x)=option_map f (w x).
Proof.
 intros x A. rewrite <- (L _ A). apply Transport.first;[exact (static_ok Y)|exact F|].
 apply (W.either_side (proj1 X));auto.
Qed.


Lemma change_sum P C G E U i f w u
 (A:product_data G C P w u) (Y:static P E U) (F:equimorphism G U f)
 (K:forall x,live P x -> f x=x)
 (I:equimorphism C E i) (L:forall x,live C x -> f x=i x)
 (J:live P u) : product_data U E P (rebased U G f w) u.
Proof.
 pose proof (static_of A) as X. pose proof (static_ok X) as O.
 pose proof (static_ok Y) as R. destruct A as (_&_&_&_&_&V&B&T&D).
 destruct Y as [M [O' [Q [S Z]]]].
 split;[exact M|]. split;[auto|]. split;[auto|]. split;[auto|]. split;[auto|].
 split;[exact (transport_valid O R F V)|].
 split;[exact (transport_coherent O R F V B)|].
 assert (Y:static P E U) by (unfold static;auto).
 split.
 - intros x y A H. rewrite (at_pattern w X Y F K I L x A) in H.
   destruct (w x) as [t|] eqn:N; inversion H;subst y.
   pose proof (T x t A N) as P0. rewrite L;auto;exact (image I t P0).
 - intros x y A H. destruct (preimage_live I x A) as (z&W0&<-).
   rewrite (at_context i w X Y F L z W0) in H.
   destruct (w z) as [t|] eqn:N; inversion H; subst y.
   rewrite (D z t W0 N). apply K;auto.
Qed.

Lemma change_reading P C G E U f w i X s a
 (A:product_data G C P w i) (Y:static P E U) (F:equimorphism G U f)
 (T:encoded X s a) (B:equimorphic X (output G w)) :
 exists j, encoded (output U (rebased U G f w)) s j.
Proof.
 pose proof (static_ok (static_of A)) as O. pose proof (static_ok Y) as R.
 pose proof (valid_of A) as V.
 destruct (proj1 (chosen_encoding T (output_ok O V)) B) as [b W0].
 exists (f b). exact (transport_tree W0 (transport_output O R F V)
      (once (output_ok R (transport_valid O R F V)))).
Qed.



Theorem common_step l r X Y s t a b :
 choose_fresh -> encoded X s a -> encoded Y t b ->
 independent_step l r X Y -> graph_step l r s t.
Proof.
 intros Choose A B (d&P&Q&C&D&G&H&k&w&w'&u&v&Spec&K&T&U0&V0&Dis&L&R&Comp&M&N).
 destruct Comp as [I [Bound [Slots _]]].
 pose proof (static_of L) as SL. pose proof (static_of R) as SR.
 destruct (Choose P Q C D G H k (tree_ok U0) (tree_ok V0) K T
    (static_ok SL) (static_ok SR) I SL SR) as
    (E&U&V&i&j&f&g&O&F&J&M1&M2&F1&F2&A1&A2&C1&C2&Square).
 destruct (change_reading L F F1 A M) as [a' Z].
 destruct (change_reading R J F2 B N) as [b' Z'].
 exists d,P,Q,E,U,V,(rebased U G f w),(rebased V H g w'),u,v,a',b'.
 split;[exact Spec|]. split;[auto|]. split;[exact (tree_ok U0)|].
 split;[exact (tree_ok V0)|]. split;[auto|]. split;[auto|]. split;[exact Dis|].
 split;[exact (change_sum L F F1 A1 M1 C1 (enc_in U0))|].
 split;[exact (change_sum R J F2 A2 M2 C2 (enc_in V0))|].
 split.
 - intros x X0. destruct (preimage_live M1 x X0) as (y&Y0&<-).
   rewrite (at_context i w SL F F1 C1 y Y0), (Square y Y0).
   rewrite (at_context j w' SR J F2 C2 (k y) (image I y Y0)), (Slots y Y0).
   destruct (w y);simpl;split;congruence.
 - split;[|auto]. intros x y a0 X0 Y0 L0 R0.
   rewrite (at_pattern w SL F F1 A1 M1 C1 x X0), (at_pattern w' SR J F2 A2 M2 C2 y Y0).
   specialize (Bound x y a0 X0 Y0 L0 R0).
   destruct (w x) as [m|],(w' y) as [n|];simpl in *; try contradiction;auto.
   destruct Bound as [C0 S]. destruct (bisim_step S) as [P0 [Q0 _]].
   right. exists (f m),(g n). split;[auto|]. split;[auto|].
   rewrite (C1 m C0), (C2 n Q0), (Square m C0).
   eapply bisim_trans; [apply bisim_sym;exact (equimorphism_rel M2 T _ P0)|].
   eapply bisim_trans; [exact S|exact (equimorphism_rel M2 T _ Q0)].
Qed.


Lemma same_context P Q C G H w w' u v
 (L:product_data G C P w u) (R:product_data H C Q w' v)
 (T:live Q v)
 (X:forall x, live C x -> (w x=None <-> w' x=None))
 (M:context_agreements P Q C w w') :
 compatible_context P Q C C w w' (fun x=>x) (fun _=>v).
Proof.
 destruct R as (_&_&_&_&_&_&_&_&D).
 split.
 - split;[now rewrite map_id|]. intros; rewrite map_id; auto.
 - split.
   + intros x y a X0 Y0 U V. destruct (M _ _ _ X0 Y0 U V) as [[-> ->]|(i&j&->&->&S)];auto.
     exact (conj (proj1 (bisim_step S)) S).
   + split.
     * intros x A. specialize (X _ A).
       destruct (w x), (w' x) as [y|] eqn:E; simpl; auto; try solve [intuition congruence].
       now rewrite (D _ _ A E).
     * intros z y Y V. now rewrite (D _ _ Y V).
Qed.
Theorem separate_step l r X Y s t a b :
 encoded X s a -> encoded Y t b -> graph_step l r s t -> independent_step l r X Y.
Proof.
 intros A B (d&P&Q&C&G&H&w&w'&u&v&a'&b'&Sp&O&K&T&U0&V0&Dis&L&R&M&S&Z&Z').
 exists d,P,Q,C,C,G,H,(fun x=>x),w,w',u,v.
 split;[auto|]. split;[auto|]. split;[auto|]. split;[auto|]. split;[auto|].
 split;[exact Dis|]. split;[exact L|]. split;[exact R|].
 split;[exact (same_context L R (enc_in V0) M S)|].
 split;[exact (same_tree A Z)|exact (same_tree B Z')].
Qed.

Theorem independent_correspondence l r X Y s t a b :
 choose_fresh -> good_rule l r -> encoded X s a -> encoded Y t b ->
 (term_step l r s t <-> independent_step l r X Y).
Proof.
 intros C L E F. rewrite (graph_correspondence s t L). split.
 - exact (separate_step E F).
 - exact (common_step C E F).
Qed.
