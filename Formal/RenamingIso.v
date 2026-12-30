(* Isomorphisms after Theorem 29. Vertex, variable and root maps
   are bijections on the exact finite supports on which they are used. *)
From Coq Require Import List Arith Bool Lia Sorting.Permutation.
Require Import Sharing Category Matching BoundNames.
Import ListNotations.
Set Implicit Arguments.

Definition inverse_on {A:Type} (P Q:A->Prop) (f g:A->A) :=
 forall x,P x -> Q (f x) /\ g (f x)=x.
Definition bijection {A:Type} (P Q:A->Prop) (f:A->A) :=
 exists g,inverse_on P Q f g /\ inverse_on Q P g f.
Definition variable G a := exists s, live G s /\ label G s=inr a.
Definition occurrence G p := valid G p /\ is_root p.

Record renames G H (f:cmap) (sigma:nat->nat) : Prop := {
 vertices_move : bijection (live G) (live H) (cv f);
 variables_move : bijection (variable G) (variable H) sigma;
 roots_move : bijection (occurrence G) (occurrence H) (ci f);
 names_move : forall x,live G x -> label H (cv f x)=letter sigma (label G x);
 exits_move : forall x,live G x -> args H (cv f x)=map (cv f) (args G x);
 valence_move : forall x,live G x -> roots H (cv f x)=roots G x;
 indices_move : forall x i,valid G (Iedge x i) -> ci f (Iedge x i)=Iedge (cv f x) i;
 fibre_move : forall p,occurrence G p -> head H (ci f p)=cv f (head G p)
}.

Definition var_at H v := match label H v with inl _=>0|inr b=>b end.
Definition sigma_of G H f a :=
 match find (fun x=>if tag_eq (label G x) (inr a) then true else false) (verts G) with
 | None=>0
 | Some x=>var_at H (cv f x)
 end.

Section Invertible.
Context {G H:graph} {f g:cmap}.
Variable F:arrow G H f.
Variable B:arrow H G g.
Variable S:same G (comp g f) unitmap.

Lemma roots_only p (I:occurrence G p) : occurrence H (ci f p).
Proof.
 destruct I as [V R]. pose proof (i_valid F _ V) as Y.
 split;auto. pose proof (proj2 S p V) as T. change (ci g (ci f p)=p) in T.
 destruct (ci f p) as [x i|x i];[|exact I].
 rewrite (i_edge B Y) in T. subst p;contradiction.
Qed.
Lemma valence_le x (X:live G x) : roots G x <= roots H (cv f x).
Proof.
 assert (N:NoDup (map (ci f) (rootrow G x))).
 { apply noDup_images;[apply row_unique;congruence|].
   intros i j U V E. apply root_row in U,V.
   destruct U as [r [-> R]], V as [s [-> T]].
   pose proof (proj2 S (Iroot x r) (conj X R)) as I.
   pose proof (proj2 S (Iroot x s) (conj X T)) as J.
   change (ci g (ci f (Iroot x r))=Iroot x r) in I.
   change (ci g (ci f (Iroot x s))=Iroot x s) in J. congruence. }
 assert (L:incl (map (ci f) (rootrow G x)) (rootrow H (cv f x))).
 { intros p I. apply in_map_iff in I. destruct I as [q [<- Q]].
   apply root_row in Q. destruct Q as [j [-> A]].
   pose proof (@roots_only (Iroot x j) (conj (conj X A) Logic.I)) as K.
   pose proof (i_commute F (Iroot x j) (conj X A)) as T.
   apply root_row. unfold occurrence in K. destruct (ci f (Iroot x j)) as [u k|u k];simpl in K,T;[tauto|].
   subst u. exists k;tauto. }
 pose proof (NoDup_incl_length N L) as M. unfold rootrow in M.
 now rewrite !length_map,!length_seq in M.
Qed.
Lemma sprout_image x a (X:live G x) (L:label G x=inr a) :
 exists b,label H (cv f x)=inr b.
Proof.
 destruct (label H (cv f x)) as [b|b] eqn:J;[|eauto].
 pose proof (v_internal B (conj (v_live F x X) (ex_intro _ b J))) as T.
 pose proof (proj1 S x X) as I. change (cv g (cv f x)=x) in I. destruct T. congruence.
Qed.
Lemma sprout_letter x a (X:live G x) (L:label G x=inr a) :
 label H (cv f x)=inr (sigma_of G H f a).
Proof.
 unfold sigma_of. destruct (find _ _) as [y|] eqn:J.
 - apply find_some in J. destruct J as [Y K].
   destruct (tag_eq (label G y) (inr a)) as [M|M];[|discriminate].
   pose proof (v_sprout F x y X Y L M) as R.
   destruct (@sprout_image y a Y M) as [b V].
   rewrite (proj1 (proj2 (proj2 (bisim_step R)))). unfold var_at. now rewrite V.
 - pose proof (find_none _ _ J _ X) as K.
   change ((if tag_eq (label G x) (inr a) then true else false)=false) in K. rewrite L in K. destruct tag_eq;congruence.
Qed.
End Invertible.

Lemma variables_inverse G H f g (F:arrow G H f) (B:arrow H G g)
 (S:same G (comp g f) unitmap) (T:same H (comp f g) unitmap) :
 inverse_on (variable G) (variable H) (sigma_of G H f) (sigma_of H G g).
Proof.
 intros a [x [X L]]. pose proof (@sprout_letter _ _ _ _ F B S x a X L) as Z.
 pose proof (v_live F x X) as Y. split;[exists (cv f x);auto|].
 pose proof (@sprout_letter _ _ _ _ B F T _ _ Y Z) as K.

 pose proof (proj1 S _ X) as I. change (cv g (cv f x)=x) in I. congruence.
Qed.

Theorem iso_renames G H f (A:graph_ok G) (D:graph_ok H) (F:arrow G H f)
 (I:iso G H f) : renames G H f (sigma_of G H f).
Proof.
 destruct I as [g [B [S T]]]. constructor.
 - exists (cv g);split;intros x X;split;[exact (v_live F x X)|exact (proj1 S x X)|
     exact (v_live B x X)|exact (proj1 T x X)].
 - exists (sigma_of H G g);split;eauto using variables_inverse.
 - exists (ci g);split;intros p P;split.
   + exact (@roots_only G H f g F B S p P).
   + exact (proj2 S p (proj1 P)).
   + exact (@roots_only H G g f B F T p P).
   + exact (proj2 T p (proj1 P)).
 - intros x X. destruct (label G x) as [i|a] eqn:L.
   + rewrite (proj1 (v_internal F (conj X (ex_intro _ i L)))),L;reflexivity.
   + exact (@sprout_letter _ _ _ _ F B S x a X L).
 - intros x X. destruct (label G x) as [i|a] eqn:L.
   + exact (proj2 (v_internal F (conj X (ex_intro _ i L)))).
   + rewrite (leaf A x X L),(leaf D _ (v_live F x X) (@sprout_letter _ _ _ _ F B S _ _ X L));reflexivity.
 - intros x X. apply Nat.le_antisymm.
   + pose proof (@valence_le H G g f B F T _ (v_live F x X)) as K.
     pose proof (proj1 S _ X) as J. change (cv g (cv f x)=x) in J. now rewrite J in K.
   + exact (@valence_le G H f g F B S _ X).
 - intros;apply (i_edge F);auto.
 - intros p [P _];apply (i_commute F);auto.
Qed.

Lemma moving_arrow G H f sigma (h:graph_ok H)
 (V:forall x, live G x -> live H (cv f x))
 (R:forall p,occurrence G p -> occurrence H (ci f p))
 (N:forall x,live G x -> label H (cv f x)=letter sigma (label G x))
 (E:forall x,live G x -> args H (cv f x)=map (cv f) (args G x))
 (K:forall x i,valid G (Iedge x i) -> ci f (Iedge x i)=Iedge (cv f x) i)
 (C:forall p,occurrence G p -> head H (ci f p)=cv f (head G p)) :
 arrow G H f.
Proof.
 constructor;auto.
 - intros x [X [a L]]. rewrite N,L,E;auto.
 - intros [x i|x i] A.
   + rewrite (K _ _ A). destruct A as [X J].
     split;auto. rewrite (E _ X),length_map;auto.
   + exact (proj1 (R _ (conj A I))).
 - intros [x i|x i] A.
   + rewrite (K _ _ A). destruct A as [X J]. simpl. rewrite (E _ X).
     rewrite nth_indep with (d':=cv f 0) by (now rewrite length_map). now rewrite map_nth.
   + exact (C _ (conj A I)).
 - intros x y a X Y L M. apply (@sprouts_match H H h h _ _ (sigma a));auto;
   [now rewrite (N x X),L|now rewrite (N y Y),M].
Qed.
Lemma renamed_arrow G H f s (h:graph_ok H) (U:renames G H f s) :
 arrow G H f.
Proof.
 destruct U as [[g [A _]] _ [r [B _]] N E _ K C].
 apply (@moving_arrow G H f s h);intros;auto;[apply A|apply B];auto.
Qed.

Definition backward (g:nat->nat) (r:pin->pin) : cmap :=
 (g,fun p=>match p with Iedge x i=>Iedge (g x) i | Iroot x i=> r (Iroot x i) end).

Lemma back_root r g p (H:is_root p) : ci (backward g r) p=r p.
Proof. destruct p;[contradiction|auto]. Qed.
Theorem renames_iso G H f s (g:graph_ok G) (h:graph_ok H) (U:renames G H f s) :
 iso G H f.
Proof.
 pose proof (renamed_arrow h U) as F.
 destruct U as [[d [A A']] [t [B B']] [r [J J']] N E Z K C].
 exists (backward d r). split.
 - apply (@moving_arrow H G (backward d r) t g).
   + intros;apply A';auto.
   + intros p P. rewrite (back_root r d _ (proj2 P)). apply J';auto.
   + intros y Y. destruct (A' y Y) as [X I].
     change (label G (d y)=letter t (label H y)).
     pose proof (N _ X) as L. rewrite I in L. rewrite L.
     destruct (label G (d y)) as [i|a] eqn:G0;[auto|].
     unfold letter. now rewrite (proj2 (B a (ex_intro _ (d y) (conj X G0)))).
   + intros y Y. destruct (A' y Y) as [X I].
     pose proof (E _ X) as W. rewrite I in W. rewrite W,map_map.
     change (args G (d y)=map (fun x=>d (cv f x)) (args G (d y))).
     symmetry. rewrite <- (map_id (args G (d y))) at 2. apply map_ext_in.
     intros z W0;exact (proj2 (A z (closed_args g _ _ X W0))).
   + reflexivity.
   + intros p P. destruct (J' _ P) as [T I]. rewrite (back_root r d _ (proj2 P)).
     pose proof (C _ T) as L. rewrite I in L. rewrite L.
     symmetry. exact (proj2 (A _ (head_in g _ (proj1 T)))).
 - split;split.
   + intros;apply A;auto.
   + intros [x i|x i] D.
     * change (ci (backward d r) (ci f (Iedge x i))=Iedge x i).
       rewrite (K _ _ D). simpl. now rewrite (proj2 (A _ (proj1 D))).
     * change (ci (backward d r) (ci f (Iroot x i))=Iroot x i).
       destruct (J _ (conj D I)) as [M W]. rewrite (back_root r d _ (proj2 M));auto.
   + intros;apply A';auto.
   + intros [x i|x i] D.
     * change (ci f (Iedge (d x) i)=Iedge x i).
       destruct (A' x (proj1 D)) as [Y I]. rewrite (K (d x) i);[now rewrite I|].
       split;auto. pose proof (E _ Y) as W. rewrite I in W.
       pose proof (proj2 D) as T. rewrite W,length_map in T;auto.
     * exact (proj2 (J' _ (conj D I))).
Qed.

Theorem isomorphism_iff G H f (g:graph_ok G) (h:graph_ok H) :
 (arrow G H f /\ iso G H f) <-> exists s,renames G H f s.
Proof.
 split.
 - intros [F A];exists (sigma_of G H f);exact (iso_renames g h F A).
 - intros [s U];split;[exact (renamed_arrow h U)|exact (renames_iso g h U)].
Qed.

Lemma vertex_permutation G H v (g:graph_ok G) (h:graph_ok H)
 (U:bijection (live G) (live H) v) :
 Permutation (map v (verts G)) (verts H).
Proof.
 destruct U as [d [V W]]. apply NoDup_Permutation;[|exact (once h)|].
 - pose proof (once g) as T.
   assert (J:forall x y,live G x -> live G y -> v x=v y -> x=y).
   { intros x y X Y I. pose proof (proj2 (V x X));pose proof (proj2 (V y Y));congruence. }
   unfold live in J. clear -T J. induction T as [|x l A B IH];simpl;constructor.
   + intro M. apply in_map_iff in M. destruct M as [y [E Y]].
     apply A. now rewrite (J x y (or_introl eq_refl) (or_intror Y) (eq_sym E)).
   + apply IH;intros;apply J;simpl;auto.
 - intros y. rewrite in_map_iff. split.
   + intros [x [<- X]]. exact (proj1 (V _ X)).
   + intros Y. exists (d y). destruct (W _ Y);auto.
Qed.
Theorem fixed_variables G H f s (g:graph_ok G) (h:graph_ok H) (U:renames G H f s)
 (I:forall a,variable G a -> s a=a) :
 equimorphism G H (cv f).
Proof.
 split;[apply vertex_permutation;auto;exact (vertices_move U)|].
 intros x X. rewrite (names_move U x X),(valence_move U x X),(exits_move U x X).
 destruct (label G x) as [i|a] eqn:L;[auto|].
 simpl. rewrite (I a (ex_intro _ x (conj X L)));auto.
Qed.

Definition transport_pins (v:nat->nat) : cmap :=
 (v,fun p=>match p with Iroot x j=>Iroot (v x) j | Iedge x j=>Iedge (v x) j end).
Theorem renaming_induces_iso G H v s (g:graph_ok G) (h:graph_ok H)
 (A:bijection (live G) (live H) v) (B:bijection (variable G) (variable H) s)
 (N:forall x,live G x -> label H (v x)=letter s (label G x))
 (E:forall x,live G x -> args H (v x)=map v (args G x))
 (V:forall x,live G x -> roots H (v x)=roots G x) :
 arrow G H (transport_pins v) /\ iso G H (transport_pins v).
Proof.
 apply (@isomorphism_iff G H (transport_pins v) g h). exists s;constructor;auto.
 - destruct A as [d [A C]]. exists (ci (transport_pins d)).
   split;intros [x i|x i] [[X L] R];[contradiction| |contradiction|];
    unfold occurrence;simpl.
   + destruct (A _ X) as [Y I]. rewrite (V _ X),I. auto.
   + destruct (C _ X) as [Y I]. pose proof (V _ Y) as Z. rewrite I in Z. rewrite <-Z,I;auto.
 - intros [x i|x i] [_ R];[contradiction|auto].
Qed.
