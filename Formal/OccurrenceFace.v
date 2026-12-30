(* A common list of frames preserves the Section 7.4 interface.
   Unlike frame composition, only the input interface is needed.
   The two inputs need not have the same pointed values. *)
From Coq Require Import List Arith Bool Lia.
Require Import Sharing Indexed RootMaps Interface Frames Stack.
Import ListNotations.
Set Implicit Arguments.

Theorem drawn_aligned f D E P Q :
 drawn f D P -> drawn f E Q -> aligned P Q.
Proof.
 intros [c [A _]] [d [B _]]. split;[exact (cover_fibres A B)|].
 intros y Y. destruct (cover_fibres B A Y) as [x X].
 exists x;now apply mate_rev.
Qed.

(* Lift Stack.incident, Stack.pos_direct and Stack.trace_in to
   arbitrary lists. An incoming edge has a specific source layer. *)
Lemma incident_at f D i U c (R:renders f D U c) (I:i<count f) a (T:pointed_at f D i a) :
 valid_address f D i a /\ incoming U (place c i (addr D a)).
Proof.
 destruct T as [[z [Z H]]|[b [B [[x [X L]] <-]]]].
 - destruct (@outside_data _ _ _ _ R i z I Z) as [Y [_ [_ M]]].
   split;[apply M;auto|]. apply (on_arg _ _ _ Y).
   change (In (place c i (addr D a)) (args U (place c i (inr z)))). rewrite (proj2 (proj2 (@read_node f D U c i (inr z) R I Z))). apply in_map,in_map;exact H.
 - split.
   + exact (@used _ _ _ _ R i b I (ex_intro _ x (conj X L)) B).
   + apply in_flat_map in X. destruct X as [p [P X]]. change (In x (args D p)) in X.
     assert (K:retained f (label D p)=true).
     { destruct (label D p) eqn:E;auto. rewrite (leaf (well D) _ P E) in X;contradiction. }
     destruct (@read_node f D U c i (inl p) R I (conj P K)) as [Y [_ W]].
     apply (on_arg _ _ _ Y). rewrite W. apply in_map. apply in_map_iff.
     exists x;split;auto. unfold follow;rewrite L,B;auto.
Qed.

Lemma positive_direct f D i U c (R:renders f D U c) (I:i<count f) a (T:direct f D a) : positive U a.
Proof.
 destruct T as [[x [X L]] B]. pose proof (incoming_live (well D) x X) as Y.
 apply in_flat_map in X. destruct X as [p [P X]]. change (In x (args D p)) in X.
 assert (K:retained f (label D p)=true).
 { destruct (label D p) eqn:E;auto. rewrite (leaf (well D) _ P E) in X;contradiction. }
 destruct (@read_node f D U c i (inl p) R I (conj P K)) as [Z [_ W]].
 exists (copy c i x). split.
 - apply (on_arg _ _ _ Z). rewrite W. apply in_map_iff. exists (inl x);split;auto.
   apply in_map_iff. exists x;split;auto. unfold follow;rewrite L,B;auto.
 - assert (Kx:node f D i (inl x)) by (simpl;rewrite L;simpl;rewrite B;auto).
   exact (eq_trans (proj1 (proj2 (read_node _ R I Kx))) L).
Qed.

Lemma trace_list f D L U c b (R:renders f D U c) (A:labels D L) :
 positive U b -> direct f D b \/ exists i, i<count f /\ exists a,pointed_at f D i a /\ kind f L i a=Some b.
Proof.
 intros [x [X H]]. apply in_flat_map in X. destruct X as [p [P X]].
 destruct (all_nodes R p P) as [i [u [I [B <-]]]].
 change (In x (args U (place c i u))) in X.
 rewrite (proj2 (proj2 (read_node _ R I B))) in X. apply in_map_iff in X.
 destruct X as [v [<- W]].
 assert (T:forall a,v=addr D a -> pointed_at f D i a ->
    exists a,pointed_at f D i a /\ kind f L i a=Some b).
 { intros a E M. exists a;split;auto. subst v.
   destruct (incident_at R I M) as [V _].
   rewrite (label_at f _ _ A V),<-(proj1 (proj2 (read_node _ R I (point f _ _ _ V)))),H;auto. }
 destruct u as [p|z];apply in_map_iff in W.
 - destruct W as [y [<- Y]]. destruct B as [P' _].
   pose proof (on_arg _ _ _ P' Y) as J.
   pose proof (closed_args (well D) _ _ P' Y) as Y'.
   unfold follow in *. destruct (label D y) as [a|a] eqn:F.
   + assert (K:node f D i (inl y)) by (simpl;rewrite F;auto).
     rewrite (proj1 (proj2 (read_node _ R I K))) in H. simpl in H;congruence.
   + destruct (remove_label f a) eqn:C.
     * right. exists i;split;[exact I|]. apply (T _ eq_refl). right;exists a;split;auto. split;auto. exists y;auto.
     * assert (K:node f D i (inl y)) by (simpl;rewrite F;simpl;rewrite C;auto).
       rewrite (proj1 (proj2 (read_node _ R I K))) in H. simpl in H.
       assert (a=b) by congruence. subst. left;split;auto;exists y;auto.
 - destruct W as [a [<- Y]]. right. exists i;split;[exact I|]. apply (T _ eq_refl). left;exists z;auto.
Qed.

Lemma positive_forward f D E P Q c d b (A:renders f D P c)
 (B:renders f E Q d) (F:face D E) : positive P b -> positive Q b.
Proof.
 intro H. destruct (tags F) as [L [X Y]].
 destruct (trace_list A X H) as [[M N]|[i [I [a [W Z]]]]].
 - eapply positive_direct;[exact B|exact (nonempty f)|].
   split;[apply (proj1 (proj2 (proj2 F)));auto|exact N].
 - assert (K:pointed_at f E i a).
   { destruct W as [W|[v [M [J U]]]]; [left;auto|].
     right;exists v. split;auto. split;auto. apply (proj1 (proj2 (proj2 F)));auto. }
   destruct (incident_at B I K) as [V T].
   exists (place d i (addr E a)). split;[exact T|].
   rewrite (label_at f _ _ Y V) in Z.
   rewrite (proj1 (proj2 (read_node _ B I (point f _ _ _ V)))).
   destruct (atnode f E i (addr E a));simpl in Z;congruence.
Qed.

Lemma occurs_forward f D E P Q c d b (A:renders f D P c)
 (B:renders f E Q d) (F:face D E) : occurs P b -> occurs Q b.
Proof.
 intros [x [X H]]. destruct (exhaustive A x X) as [i [I [[y [Y [K <-]]]|[z [Z <-]]]]].
 - destruct (inside_data A y I Y K) as [_ [N _]].
   assert (T:occurs D b) by (exists y;split;congruence).
   destruct (proj1 (proj1 (proj2 F) b) T) as [v [J L]].
   assert (M:retained f (label E v)=true) by (rewrite L;congruence).
   destruct (inside_data B v I J M) as [P1 [P2 _]].
   exists (copy d i v);split;congruence.
 - destruct (outside_data A z I Z) as [_ [N _]], (outside_data B z I Z) as [P1 [P2 _]].
   exists (extra d i z);split;congruence.
Qed.

Lemma anchored_tag f D P c (A:renders f D P c) L (X:labels D L) a
 (V:valid_address f D 0 a) :
 tag (label P (locate c 0 a))=kind f L 0 a.
Proof.
 rewrite (label_at f _ _ X V), (location _ _ A V).
 now rewrite (proj1 (proj2 (read_node _ A (nonempty f) (point f _ _ _ V)))).
Qed.
Theorem frame_interface f D E P Q :
 face D E -> drawn f D P -> drawn f E Q -> face P Q.
Proof.
 intros F M N. split;[exact (drawn_aligned M N)|].
 destruct M as [c [A _]], N as [d [B _]].
 split;[intro a;split;[exact (occurs_forward (b:=a) A B F)|exact (occurs_forward (b:=a) B A (face_rev F))]|].
 split;[intro a;split;[exact (positive_forward (b:=a) A B F)|exact (positive_forward (b:=a) B A (face_rev F))]|].
 intros x y [X [Y [J K]]] a. destruct (tags F) as [L [G H]].
 destruct (root_out A X) as [u [U I]],(root_out B Y) as [v [V T]].
 rewrite <-J,<-K,U in V. inversion V;subst v.
 pose proof (anchored_tag A G u (proj1 (root_in A _ U))) as E1.
 pose proof (anchored_tag B H u (proj1 (root_in B _ U))) as E2.
 rewrite I in E1;rewrite T in E2. rewrite <-E1 in E2.
 destruct (label P x),(label Q y);simpl in E2;intuition congruence.
Qed.
