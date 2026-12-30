(* A pushout of preserving regular monomorphisms whose inverse image
   is not even a weak pushout. Uses the Category.v arrows on actual
   finite drags and tests the universal properties against all drags.
   Maps are compared only on their vertex and incidence domains. *)
From Coq Require Import List Arith Lia.
Require Import Sharing Category.
Import ListNotations.
Set Implicit Arguments.

Definition Com (K:graph) (i j p q:cmap) := same K (comp p i) (comp q j).
Definition Uniq (G:graph) (P:cmap->Prop) :=
  exists h, P h /\ forall g, P g -> same G g h.
Definition Square K A B D i j p q :=
  arrow K A i /\ arrow K B j /\ arrow A D p /\ arrow B D q /\ Com K i j p q.
Definition PO ar K A B D i j p q :=
  Square K A B D i j p q /\
  forall H f g, object ar H -> arrow A H f -> arrow B H g ->
  Com K i j f g -> Uniq D (fun h =>
     arrow D H h /\ same A (comp h p) f /\ same B (comp h q) g).
Definition PB ar K A B D i j p q :=
  Square K A B D i j p q /\
  forall H f g, object ar H -> arrow H A f -> arrow H B g ->
  Com H f g p q -> Uniq H (fun h =>
     arrow H K h /\ same H (comp i h) f /\ same H (comp j h) g).
Definition Equalizer ar K A D i p q :=
  arrow K A i /\ arrow A D p /\ arrow A D q /\ Com K i i p q /\
  forall H f, object ar H -> arrow H A f -> Com H f f p q ->
  Uniq H (fun h => arrow H K h /\ same H (comp i h) f).
Definition RegMono ar K A i :=
  exists D p q, object ar D /\ Equalizer ar K A D i p q.
Definition StableWeak ar :=
 forall K A B D K' A' B' D' i j p q i' j' p' q' k a b d,
  object ar K -> object ar A -> object ar B -> object ar D ->
  object ar K' -> object ar A' -> object ar B' -> object ar D' ->
  RegMono ar K A i -> RegMono ar K B j ->
  preserving K A i -> preserving K B j ->
  PO ar K A B D i j p q ->
  PB ar A' A D' D a p' p d -> PB ar B' B D' D b q' q d ->
  PB ar K' K A' A k i' i a -> PB ar K' K B' B k j' j b ->
  Square K' A' B' D' i' j' p' q' ->
  forall H f g, object ar H -> arrow A' H f -> arrow B' H g ->
    Com K' i' j' f g -> exists h,
     arrow D' H h /\ same A' (comp h p') f /\ same B' (comp h q') g.

Definition pts (l:list nat) (a:nat->nat) :=
  Graph l (fun x=>inr (a x)) (fun _=>[]) (fun _=>1).
Definition const0 (_:nat) := 0.
Definition Spts l := pts l const0.
Lemma obj_pts ar l a : NoDup l -> object ar (pts l a).
Proof.
 intro D. split.
 - constructor; simpl; auto; try contradiction.
 - split; [intros x z V E;discriminate|].
   intros x V;right. exists (Iroot x 0). split; [split;auto|auto].
Qed.
Lemma pin_pts l a j : valid (pts l a) j <->
  exists x, In x l /\ j=Iroot x 0.
Proof.
 destruct j as [x i|x i]; simpl.
 - split;[intros [_ H];lia|intros [? [? E]];discriminate].
 - split; [intros [V H];replace i with 0 by lia;eauto|].
   intros [? [V E]]. inversion E;subst;auto.
Qed.
Lemma pin_pts_head l a j : valid (pts l a) j ->
   In (head (pts l a) j) l /\ j=Iroot (head (pts l a) j) 0.
Proof. rewrite pin_pts;intros [x [V ->]];auto. Qed.
Lemma unitSame G : Com G unitmap unitmap unitmap unitmap.
Proof. split;reflexivity. Qed.
Lemma same_id G f : same G f f.
Proof. split;reflexivity. Qed.
Lemma Sarr l H f :
 (forall x, In x l -> valid H (ci f (Iroot x 0)) /\
                         head H (ci f (Iroot x 0)) = cv f x) ->
 (forall x y, In x l -> In y l -> bisim H H (cv f x) (cv f y)) ->
 arrow (Spts l) H f.
Proof.
 intros P Q. constructor.
 - intros x X; exact (proj1 (bisim_step (Q x x X X))).
 - intros x [_ [? E]];discriminate.
 - intros u i [_ I]; simpl in I;lia.
 - intros j V; apply pin_pts in V as [x [X ->]]; exact (proj1 (P x X)).
 - intros j V; apply pin_pts in V as [x [X ->]]; exact (proj2 (P x X)).
 - intros;apply Q;assumption.
Qed.
Lemma Sinc l m : incl l m -> arrow (Spts l) (Spts m) unitmap.
Proof.
 intro I. constructor.
 - exact I.
 - intros x [_ [? E]];discriminate.
 - reflexivity.
 - intros j V; apply pin_pts in V as [x [X ->]];split;[apply I;exact X|auto].
 - intros j V; apply pin_pts in V as [x [X ->]];reflexivity.
 - intros x y a X Y _ _. exists (fun u v=>In u m /\ In v m).
   split;[intros u v [U V];repeat split;auto|split;apply I;auto].
Qed.

Lemma Srestriction G f m (O:graph_ok G) (F:arrow G (Spts m) f) l :
 (forall x, live G x -> In (cv f x) l) -> arrow G (Spts l) f.
Proof.
 intro Q. constructor.
 - exact Q.
 - intros x X;exact (v_internal F X).
 - intros;now apply (i_edge F).
 - intros j J. pose proof (pin_pts_head _ _ (ci f j) (i_valid F j J)) as [_ E].
   change (ci f j=Iroot (head (Spts m) (ci f j)) 0) in E. rewrite (i_commute F j J) in E. rewrite E;split;[apply Q;now apply (head_in O)|auto].
 - intros;now apply (i_commute F).
 - intros x y a X Y _ _. exists (fun u v => In u l /\ In v l).
   split;[intros u v [U V];repeat split;auto|split;apply Q;auto].
Qed.

Lemma Spull ar l m n o :
  incl m o -> incl n o -> (forall x, In x l <-> In x m /\ In x n) ->
  PB ar (Spts l) (Spts m) (Spts n) (Spts o) unitmap unitmap unitmap unitmap.
Proof.
 intros M N U. split.
 - assert (I:incl l m) by (unfold incl;firstorder).
   assert (J:incl l n) by (unfold incl;firstorder).
   unfold Square;repeat apply conj;auto using Sinc,unitSame.
 - intros G f g [O _] F Z C. change (same G f g) in C.
   exists f;split.
   + split;[|split;[split;reflexivity|exact C]].
     apply (Srestriction O F).
     intros x X. apply U. split;[exact (v_live F x X)|].
     rewrite (proj1 C x X);exact (v_live Z x X).
   + intros h [_ [H _]]. exact H.
Qed.
Lemma Spres l m (I:incl l m) : preserving (Spts l) (Spts m) unitmap.
Proof.
 intros x X. exists [Iroot x 0],[Iroot x 0]. split.
 - split;[constructor;[simpl;auto|constructor]|].
   intros i;split.
   + intros [<-|[]];split;[split;auto|split;[reflexivity|right;exact Logic.I]].
   + intros [V [E _]]. apply pin_pts in V as [y [Y ->]].
     change (y=x) in E;subst;left;reflexivity.
 - split;[|reflexivity]. split;[constructor;[simpl;auto|constructor]|].
   intros i;split.
   + intros [<-|[]];split;[split;[apply I;exact X|auto]|auto].
   + intros [V E]. apply pin_pts in V as [y [Y ->]].
     change (y=x) in E;subst;left;reflexivity.
Qed.
Definition down:cmap := (const0,fun _=>Iroot 0 0).
Lemma first_regular ar l (D:NoDup l) (Z:In 0 l) :
 RegMono ar (Spts [0]) (Spts l) unitmap.
Proof.
 pose proof (obj_pts ar const0 D) as O.
 exists (Spts l),unitmap,down. split;[exact O|].
 unfold Equalizer. split;[apply Sinc;intros x [<-|[]];auto|].
 split;[apply identity;exact (proj1 O)|]. split.
 - apply Sarr.
   + intros;split;[split;auto|auto].
   + intros;apply (bisim_refl (proj1 O));exact Z.
 - split.
   + split;[intros x [<-|[]];reflexivity|].
     intros j J; apply pin_pts in J as [x [[<-|[]] ->]];reflexivity.
   + intros G f [OK _] F [E _].
     exists f;split;[|intros h [_ A];exact A].
     split;[|split;reflexivity]. apply (Srestriction OK F).
     intros x X;left;symmetry;exact (E x X).
Qed.

Definition merge (m:list nat) (f g:cmap) : cmap :=
 ((fun x=>if in_dec Nat.eq_dec x m then cv f x else cv g x),
  (fun j=>if in_dec Nat.eq_dec (head dot j) m then ci f j else ci g j)).
Lemma Sglue ar l m n o (z:nat) :
  (forall x, In x l <-> In x m /\ In x n) ->
  (forall x, In x o <-> In x m \/ In x n) -> In z l ->
  PO ar (Spts l) (Spts m) (Spts n) (Spts o) unitmap unitmap unitmap unitmap.
Proof.
 intros Inter Union Z.
 assert (lm:incl l m) by (intros u U;exact (proj1 (proj1 (Inter u) U))).
 assert (ln:incl l n) by (intros u U;exact (proj2 (proj1 (Inter u) U))).
 assert (mo:incl m o) by (intros u U;apply Union;auto).
 assert (no:incl n o) by (intros u U;apply Union;auto).
 split.
 - unfold Square;repeat apply conj;auto using Sinc,unitSame.
 - intros G f g _ F J C. change (same (Spts l) f g) in C.
   assert (M:same (Spts m) (merge m f g) f).
   { split.
     - intros x X; simpl; destruct (in_dec Nat.eq_dec x m);[auto|contradiction].
     - intros j V;apply pin_pts in V as [x [X ->]].
       simpl;destruct (in_dec Nat.eq_dec x m);[auto|contradiction]. }
   assert (N:same (Spts n) (merge m f g) g).
   { split.
     - intros x X; simpl;destruct (in_dec Nat.eq_dec x m);[|reflexivity].
       apply (proj1 C);apply (proj2 (Inter x));auto.
     - intros j V;apply pin_pts in V as [x [X ->]].
       simpl;destruct (in_dec Nat.eq_dec x m);[|reflexivity].
       apply (proj2 C);split;[apply (proj2 (Inter x));auto|auto]. }
   exists (merge m f g). split.
   + split;[|split;[exact M|exact N]]. apply Sarr.
     * intros x X;apply Union in X as [U|U].
       -- assert (V:valid (Spts m) (Iroot x 0)) by (split;auto).
          rewrite (proj2 M _ V), (proj1 M x U).
          exact (conj (i_valid F _ V) (i_commute F _ V)).
       -- assert (V:valid (Spts n) (Iroot x 0)) by (split;auto).
          rewrite (proj2 N _ V), (proj1 N x U).
          exact (conj (i_valid J _ V) (i_commute J _ V)).
     * assert (P:forall x, In x o -> bisim G G (cv (merge m f g) x) (cv f z)).
       { intros x X;apply Union in X as [U|U].
         - rewrite (proj1 M x U);eapply v_sprout;[exact F|exact U|apply lm;exact Z|reflexivity|reflexivity].
         - rewrite (proj1 N x U),(proj1 C z Z);eapply v_sprout;[exact J|exact U|apply ln;exact Z|reflexivity|reflexivity]. }
       intros x y X Y;eapply bisim_trans;[exact (P x X)|apply bisim_sym;exact (P y Y)].
   + intros h [_ [U V]]. change (same (Spts m) h f) in U.
     change (same (Spts n) h g) in V.
     split.
     * intros x X;destruct (proj1 (Union x) X) as [B|B].
       -- rewrite (proj1 M x B);apply (proj1 U);exact B.
       -- rewrite (proj1 N x B);apply (proj1 V);exact B.
     * intros j P; apply pin_pts in P as [x [X ->]].
       destruct (proj1 (Union x) X) as [B|B].
       -- assert (L:valid (Spts m) (Iroot x 0)) by (split;auto).
          rewrite (proj2 M _ L);apply (proj2 U);exact L.
       -- assert (L:valid (Spts n) (Iroot x 0)) by (split;auto).
          rewrite (proj2 N _ L);apply (proj2 V);exact L.
Qed.

Definition apart := pts [1;2] (fun x=>x).
Lemma singleton_apart x (X:In x [1;2]) : arrow (Spts [x]) apart unitmap.
Proof.
 apply Sarr.
 - intros u [<-|[]];split;[split;auto|auto].
 - intros u v [<-|[]] [E|[]]. subst.
   apply (bisim_refl (proj1 (@obj_pts const0 [1;2] (fun x=>x)
      ltac:(repeat constructor;simpl;intuition discriminate))));exact X.
Qed.
Lemma cannot_merge :
 ~ exists h, arrow (Spts [1;2]) apart h /\ same (Spts [1]) (comp h unitmap) unitmap /\
     same (Spts [2]) (comp h unitmap) unitmap.
Proof.
 intros [h [F [[A _] [B _]]]].
 assert (E:cv h 1=1) by (exact (A 1 (or_introl eq_refl))).
 assert (D:cv h 2=2) by (exact (B 2 (or_introl eq_refl))).
 pose proof (@v_sprout _ _ _ F 1 2 0 (or_introl eq_refl)
     (or_intror (or_introl eq_refl)) eq_refl eq_refl) as Z.
 rewrite E,D in Z. destruct (bisim_step Z) as [_ [_ [C _]]]. discriminate.
Qed.
Ltac incl_fin := unfold incl; intros; simpl in *; intuition congruence.
Ltac pts_obj := apply obj_pts; repeat constructor;simpl;intuition discriminate.
Theorem regular_failure (ar:nat->nat) : ~StableWeak ar.
Proof.
 intro H. apply cannot_merge.
 apply (H (Spts [0]) (Spts [0;1]) (Spts [0;2]) (Spts [0;1;2])
          (Spts []) (Spts [1]) (Spts [2]) (Spts [1;2])
          unitmap unitmap unitmap unitmap unitmap unitmap unitmap unitmap
          unitmap unitmap unitmap unitmap).
 - pts_obj.
 - pts_obj.
 - pts_obj.
 - pts_obj.
 - pts_obj.
 - pts_obj.
 - pts_obj.
 - pts_obj.
 - apply first_regular;[repeat constructor;simpl;intuition discriminate|simpl;auto].
 - apply first_regular;[repeat constructor;simpl;intuition discriminate|simpl;auto].
 - apply Spres;incl_fin.
 - apply Spres;incl_fin.
 - apply Sglue with (z:=0);intros;simpl;intuition congruence.
 - apply Spull;incl_fin.
 - apply Spull;incl_fin.
 - apply Spull;incl_fin.
 - apply Spull;incl_fin.
 - unfold Square;repeat apply conj;first [apply Sinc;incl_fin| reflexivity].
 - unfold apart;pts_obj.
 - apply singleton_apart;simpl;auto.
 - apply singleton_apart;simpl;auto.
 - apply unitSame.
Qed.
