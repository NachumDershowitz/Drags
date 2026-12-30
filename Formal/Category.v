(* Sections 2 and 3. Equalities of maps are on their actual domains.
   Indexed edges and root occurrences are tagged. Both use zero-based indices. *)
From Coq Require Import List Arith Lia.
Require Import Sharing.
Import ListNotations.
Set Implicit Arguments.
Inductive pin := Iedge (u i:nat) | Iroot (v j:nat).
Definition valid (G:graph) p :=
 match p with
 | Iedge u i => live G u /\ i < length (args G u)
 | Iroot v j => live G v /\ j < roots G v
 end.
Definition head (G:graph) p :=
 match p with Iedge u i => nth i (args G u) 0 | Iroot v _ => v end.
Definition internal G x := live G x /\ exists a, label G x=inl a.
Definition endpt G x := exists p, valid G p /\ head G p=x.
Definition regular G := forall x, live G x -> internal G x \/ endpt G x.
Definition ranked (ar:nat->nat) G := forall x a, live G x ->
  label G x=inl a -> length (args G x)=ar a.
Definition object ar G := graph_ok G /\ ranked ar G /\ regular G.
Lemma head_in G : graph_ok G -> forall j, valid G j -> live G (head G j).
Proof.
 intros ok [u i|u i] [U I]; simpl; auto.
 eapply closed_args; [exact ok|exact U|apply nth_In; exact I].
Qed.
Lemma edge_int G : graph_ok G -> forall u i, valid G (Iedge u i) -> internal G u.
Proof.
 intros ok u i [U I]. split; auto. destruct (label G u) eqn:L; eauto.
 rewrite (leaf ok u U L) in I. simpl in I; lia.
Qed.
Definition cmap := ((nat -> nat) * (pin -> pin))%type.
Definition cv (f:cmap) := fst f.
Definition ci (f:cmap) := snd f.
Definition same G (f g:cmap) :=
 (forall x, live G x -> cv f x = cv g x) /\
 (forall j, valid G j -> ci f j = ci g j).
Definition comp (g f:cmap) : cmap := (fun x=>cv g (cv f x),fun i=>ci g (ci f i)).
Definition unitmap : cmap := (fun x=>x,fun i=>i).
Record arrow (G H:graph) (f:cmap) : Prop := {
 v_live : forall x, live G x -> live H (cv f x);
 v_internal : forall x, internal G x ->
    label H (cv f x) = label G x /\ args H (cv f x)=map (cv f) (args G x);
 i_edge : forall u i, valid G (Iedge u i) -> ci f (Iedge u i)=Iedge (cv f u) i;
 i_valid : forall j, valid G j -> valid H (ci f j);
 i_commute : forall j, valid G j -> head H (ci f j) = cv f (head G j);
 v_sprout : forall x y a, live G x -> live G y ->
    label G x = inr a -> label G y=inr a -> bisim H H (cv f x) (cv f y)
}.
Lemma int_map G H f (F:arrow G H f) x : internal G x -> internal H (cv f x).
Proof.
 intros [V [a L]]. split; [exact (v_live F x V)|].
 exists a. rewrite (proj1 (v_internal F (conj V (ex_intro _ a L)))); exact L.
Qed.
Lemma map_point G H f (F:arrow G H f) x y :
 bisim G G x y -> bisim H H (cv f x) (cv f y).
Proof.
 intro B.
 set (R:=fun u v => bisim H H u v \/
      exists a b, bisim G G a b /\ cv f a=u /\ cv f b=v).
 exists R. split; [|right; eauto].
 assert (lift:forall u v, bisim H H u v ->
     live H u /\ live H v /\ label H u=label H v /\ Forall2 R (args H u) (args H v)).
 { intros u v h. destruct (bisim_step h) as [U [V [E D]]].
   repeat split; auto. eapply all_mono; [|exact D]; intros; left; auto. }
 intros u v [h|[a [b [P [<- <-]]]]]; [apply lift; exact h|].
 destruct (bisim_step P) as [A [C [L D]]].
 destruct (label G a) as [z|z] eqn:E.
 - assert (Ia:internal G a) by (split; eauto).
   assert (Ib:internal G b) by (split; eauto).
   destruct (v_internal F Ia) as [La Da].
   destruct (v_internal F Ib) as [Lb Db].
   repeat split; eauto using v_live. congruence.
   rewrite Da, Db. eapply all_map; [|exact D]. intros; right; eauto.
 - apply lift. eapply v_sprout; eauto.
Qed.
Lemma identity G (ok:graph_ok G) : arrow G G unitmap.
Proof.
 constructor; try solve [unfold cv,ci,unitmap; simpl; auto].
 - intros; split; simpl; auto. now rewrite map_id.
 - intros. eapply sprouts_match; eauto.
Qed.
Lemma compose G H K f g : arrow G H f -> arrow H K g -> arrow G K (comp g f).
Proof.
 intros F J. constructor; unfold comp,cv,ci; simpl; fold (cv g) (cv f) (ci g) (ci f).
 - intros; eauto using v_live.
 - intros x X. destruct (v_internal F X) as [A B].
   destruct (v_internal J (int_map F X)) as [C D].
   split; [congruence|rewrite D,B,map_map; reflexivity].
 - intros u i e. pose proof (i_valid F (Iedge u i) e) as V.
   rewrite (@i_edge G H f F u i e) in V|-*. exact (i_edge J V).
 - intros; eauto using i_valid.
 - intros j V. rewrite (i_commute J _ (i_valid F _ V)), (i_commute F _ V); auto.
 - intros. apply (map_point J). eapply v_sprout; eauto.
Qed.

(* Equality of arrows is a setoid. *)
Lemma same_equiv G : (forall f, same G f f) /\
 (forall f g, same G f g -> same G g f) /\
 (forall f g h, same G f g -> same G g h -> same G f h).
Proof. unfold same. firstorder congruence. Qed.
Lemma comp_respects G H f f' g g' :
 arrow G H f -> same G f f' -> same H g g' ->
 same G (comp g f) (comp g' f').
Proof.
 intros F [X Y] [U V]; split.
 - intros x L; change (cv g (cv f x)=cv g' (cv f' x)).
   rewrite <- (X x L). apply U. now apply (v_live F).
 - intros j L; change (ci g (ci f j)=ci g' (ci f' j)).
   rewrite <- (Y j L). apply V. now apply (i_valid F).
Qed.
Lemma cat_laws G f g h :
 same G (comp h (comp g f)) (comp (comp h g) f) /\
 same G (comp f unitmap) f /\ same G (comp unitmap f) f.
Proof. unfold same; repeat split; reflexivity. Qed.

Definition covered_term ar G :=
 graph_ok G /\ ranked ar G /\ exists u,
 live G u /\ roots G u=1 /\ (forall v, live G v -> v<>u ->
 roots G v=0 /\ exists j k, valid G (Iedge j k) /\ head G (Iedge j k)=v).
Lemma term_object ar G : covered_term ar G -> object ar G.
Proof.
 intros [ok [r [u [U [R B]]]]]; split; [exact ok|]. split; [exact r|].
 intros x L; right. destruct (Nat.eq_dec x u) as [->|N].
 - exists (Iroot u 0). simpl. repeat split; auto; lia.
 - destruct (B x L N) as [_ [j [k A]]]. exists (Iedge j k); exact A.
Qed.
(* Full subcategory by restriction of objects, with precisely the same homs. *)
Theorem category29 ar :
 (forall G, object ar G -> arrow G G unitmap) /\
 (forall G H K f g, arrow G H f -> arrow H K g -> arrow G K (comp g f)) /\
 (forall G f g h, same G (comp h (comp g f)) (comp (comp h g) f) /\
 same G (comp f unitmap) f /\ same G (comp unitmap f) f) /\
 (forall G, covered_term ar G -> object ar G).
Proof.
 split; [intros G [P _];auto using identity|].
 split; [exact compose|]. split; [exact cat_laws|apply term_object].
Qed.
Definition internal_inj G f := forall x y, internal G x -> internal G y ->
 cv f x=cv f y -> x=y.
Definition pin_inj G f := forall i j, valid G i -> valid G j -> ci f i=ci f j -> i=j.
Definition strict G f := internal_inj G f /\ pin_inj G f.
Definition is_edge p := match p with Iedge _ _=>True|_=>False end.
Definition is_root p := match p with Iroot _ _=>True|_=>False end.
Definition weak G f := internal_inj G f /\
 (forall p q, valid G p -> valid G q -> is_root p -> is_root q ->
    ci f p=ci f q -> p=q) /\
 (forall e r, valid G e -> valid G r -> is_edge e -> is_root r ->
   ci f e=ci f r -> exists d, valid G d /\ is_edge d /\
   (exists a, label G (head G d)=inr a) /\ ci f d=ci f r).
Lemma edge17 G H f (O:graph_ok G) (F:arrow G H f) (I:internal_inj G f) :
 forall p q, valid G p -> valid G q -> is_edge p -> is_edge q ->
              ci f p=ci f q -> p=q.
Proof.
 intros [x k|x k] [y l|y l] P Q A B E; try contradiction.
 rewrite (i_edge F P), (i_edge F Q) in E. injection E as D J.
 pose proof (I x y (edge_int O P) (edge_int O Q) D). congruence.
Qed.
Lemma strict_characterization G H f (O:graph_ok G) (F:arrow G H f) :
 strict G f <-> weak G f /\ (forall e r, valid G e -> valid G r ->
   is_edge e -> is_root r -> ci f e<>ci f r).
Proof.
 split.
 - intros [I J]. assert (D:forall e r, valid G e -> valid G r ->
   is_edge e -> is_root r -> ci f e<>ci f r).
   { intros e r E R A B C. specialize (J e r E R C); subst.
     destruct r; contradiction. }
   split; [|exact D]. split; [exact I|]. split; [eauto|].
   intros e r E R A B C. exfalso; exact (D e r E R A B C).
 - intros [[I [J _]] D]; split; [exact I|].
   intros [x k|x k] [y l|y l] A B C.
   + eapply edge17; eauto; exact Logic.I.
   + exfalso. eapply D; [exact A|exact B|exact Logic.I|exact Logic.I|assumption].
   + exfalso. eapply D; [exact B|exact A|exact Logic.I|exact Logic.I|symmetry; assumption].
   + eapply J; eauto; exact Logic.I.
Qed.

Definition cancellative ar G k := forall D f g, object ar D ->
 arrow D G f -> arrow D G g -> same D (comp k f) (comp k g) -> same D f g.
Lemma cancel_forward ar G k : strict G k -> cancellative ar G k.
Proof.
 intros [I J] D f g [_ [_ OK]] F B [C L].
 assert (Pi:forall j,valid D j -> ci f j=ci g j).
 { intros j v. apply J; [apply (i_valid F)|apply (i_valid B)|apply L]; auto. }
 split; auto. intros x U. destruct (OK x U) as [i|[j [v <-]]].
 - apply I; [exact (int_map F i)|exact (int_map B i)|apply C; exact U].
 - rewrite <- (i_commute F j v), <- (i_commute B j v), Pi; auto.
Qed.
(* One rooted sprout tests the joint incidence map. *)
Definition dot := Graph [0] (fun _ => inr 0) (fun _=>[]) (fun _=>1).
Lemma dot_obj ar : object ar dot.
Proof.
 unfold object, ranked, regular. split.
 - constructor; simpl; try solve [constructor; simpl; auto; constructor].
 - split.
   + intros; discriminate.
   + intros x L. right. exists (Iroot x 0). simpl. repeat split; auto.
Qed.
Definition point G p : cmap := (fun _=>head G p,fun _=>p).
Lemma point_arrow G (O:graph_ok G) p : valid G p -> arrow dot G (point G p).
Proof.
 intros V. pose proof (head_in O p V) as L. constructor; simpl; auto.
 - intros x [_ [a E]]; discriminate.
 - intros u i [_ H]; simpl in H; lia.
 - intros; apply bisim_refl; auto.
Qed.
Lemma cancel_pins ar G H k (O:graph_ok G) (K:arrow G H k) :
 cancellative ar G k -> pin_inj G k.
Proof.
 intros C p q V W E.
 assert (S:same dot (comp k (point G p)) (comp k (point G q))).
 { split; intros; change (cv k (head G p)=cv k (head G q)) || exact E.
   now rewrite <- (i_commute K p V), <- (i_commute K q W), E. }
 exact (proj2 (C _ _ _ (dot_obj ar) (point_arrow O p V) (point_arrow O q W) S)
   (Iroot 0 0) (conj (or_introl eq_refl) (Nat.lt_0_succ 0))).
Qed.

(* A corolla with one different variable per exit probes internal vertices. *)
Definition fan (a n:nat) := Graph (seq 0 (S n))
 (fun x=>match x with 0=>inl a | S i=>inr i end)
 (fun x=> match x with 0=>map S (seq 0 n)|_=>[] end) (fun _=>0).
Lemma fan_live a n x : live (fan a n) x <-> x<=n.
Proof. change (In x (seq 0 (S n)) <-> x<=n). rewrite in_seq. lia. Qed.
Lemma map_indices (l:list nat) :
  map (fun i=>nth i l 0) (seq 0 (length l))=l.
Proof.
 induction l as [|u l IH]; auto. simpl. f_equal.
 rewrite <- seq_shift, map_map. exact IH.
Qed.
Lemma nth_fan n i (L:i<n) : nth i (map S (seq 0 n)) 0 = S i.
Proof.
 rewrite nth_indep with (d':=S 0) by (rewrite length_map, length_seq;auto).
 rewrite map_nth, seq_nth; auto.
Qed.
Lemma fan_obj ar a : object ar (fan a (ar a)).
Proof.
 split.
 - constructor.
   + apply seq_NoDup.
   + intros [|x] y U I; [|contradiction].
     apply fan_live. apply in_map_iff in I. destruct I as [k [<- L]].
     apply in_seq in L; lia.
   + intros [|x] b L E; [discriminate|auto].
 - split.
   + intros [|x] b L E; [|discriminate]. simpl in E. injection E as <-.
     change (length (map S (seq 0 (ar a)))=ar a). now rewrite length_map,length_seq.
   + intros [|x] L.
     * left; split; [exact L|exists a; auto].
     * right. apply fan_live in L. exists (Iedge 0 x); split.
       -- split; [apply fan_live;lia|].
          change (x<length (map S (seq 0 (ar a)))). rewrite length_map,length_seq;lia.
       -- apply nth_fan; lia.
Qed.
Definition adapter G u : cmap :=
 (fun x=> match x with 0=>u| S i=>nth i (args G u) 0 end,
  fun p=>match p with Iedge _ i=>Iedge u i|z=>z end).
Lemma adapter_live G a u (O:graph_ok G) (U:live G u) x :
 live (fan a (length (args G u))) x -> live G (cv (adapter G u) x).
Proof.
 intro H. apply fan_live in H. destruct x as [|i]; [auto|].
 eapply closed_args; [exact O|exact U|]. apply nth_In; lia.
Qed.
Lemma adapter_arrow G a u (O:graph_ok G) (U:live G u) (L:label G u=inl a) :
 arrow (fan a (length (args G u))) G (adapter G u).
Proof.
 constructor.
 - apply adapter_live; auto.
 - intros [|x] [_ [z E]]; [|discriminate].
   split; [exact L|]. change (args G u=map (cv (adapter G u)) (map S (seq 0 (length (args G u))))).
   rewrite map_map; symmetry; apply map_indices.
 - intros [|x] i [_ I]; [reflexivity|simpl in I;lia].
 - intros [[|x] i|x i] [_ I]; try (simpl in I;lia). split; [exact U|].
   change (i < length (map S (seq 0 (length (args G u))))) in I.
   now rewrite length_map,length_seq in I.
 - intros [[|x] i|x i] [_ I]; try (simpl in I;lia).
   change (i < length (map S (seq 0 (length (args G u))))) in I.
   rewrite length_map,length_seq in I.
   change (nth i (args G u) 0=cv (adapter G u) (nth i (map S (seq 0 (length (args G u)))) 0)).
   now rewrite nth_fan.
 - intros [|x] [|y] z X Y A B; try discriminate. simpl in A,B.
   assert (x=y) by congruence. subst y. apply bisim_refl; auto.
   exact (@adapter_live G a u O U (S x) X).
Qed.
Lemma cancel_nodes ar G H k (O:graph_ok G) (R:ranked ar G) (K:arrow G H k) :
 cancellative ar G k -> internal_inj G k.
Proof.
 intros C x y X Y e. destruct (v_internal K X) as [L A].
 destruct (v_internal K Y) as [M B].
 destruct X as [U [a W]]. destruct Y as [V _].
 assert (Z:label G y=inl a) by congruence.
 assert (P:arrow (fan a (ar a)) G (adapter G x)).
 { rewrite <- (R x a U W); now apply adapter_arrow. }
 assert (Q:arrow (fan a (ar a)) G (adapter G y)).
 { rewrite <- (R y a V Z); now apply adapter_arrow. }
 assert (D:same (fan a (ar a)) (comp k (adapter G x)) (comp k (adapter G y))).
 { split.
   - intros [|i] I; [exact e|]. apply fan_live in I.
     change (cv k (nth i (args G x) 0)=cv k (nth i (args G y) 0)).
     rewrite <- (map_nth (cv k) (args G x) 0 i), <- (map_nth (cv k) (args G y) 0 i), <- A, <- B, e. reflexivity.
   - intros [[|u] i|u i] I; try solve [destruct I as [_ I];simpl in I;lia].
     pose proof (i_valid P _ I) as F. pose proof (i_valid Q _ I) as T.
     change (valid G (Iedge x i)) in F. change (valid G (Iedge y i)) in T.
     change (ci k (Iedge x i)=ci k (Iedge y i)).
     now rewrite (i_edge K F),(i_edge K T),e. }
 apply (proj1 (C _ _ _ (fan_obj ar a) P Q D) 0). 
 apply fan_live; lia.
Qed.
Theorem proposition19 ar G H k (A:object ar G) (K:arrow G H k) :
 strict G k <-> cancellative ar G k.
Proof.
 destruct A as [O [R _]]. split; [apply cancel_forward|].
 intros C. split; [eapply cancel_nodes|eapply cancel_pins]; eauto.
Qed.

Definition inclusion G H f :=
 (forall x, internal G x -> cv f x=x) /\
 (forall j, valid G j -> is_root j -> is_root (ci f j)) /\
 (forall i j, valid G i -> valid G j -> is_root i -> is_root j ->
 ci f i=ci f j -> i=j) /\
 (forall t, valid H t -> is_root t -> exists i, valid G i /\ is_root i /\ ci f i=t).
Definition iso G H f := exists g, arrow H G g /\
 same G (comp g f) unitmap /\ same H (comp f g) unitmap.
Lemma strict_comp G H f g (F:arrow G H f) : strict G f -> strict H g -> strict G (comp g f).
Proof.
 intros [I J] [A B]; split.
 - intros x y X Y E; apply I; auto. apply A; eauto using int_map.
 - intros p q P Q E; apply J; auto. apply B; eauto using i_valid.
Qed.
Lemma inclusion_comp G H K f g (F:arrow G H f) :
 inclusion G H f -> inclusion H K g -> inclusion G K (comp g f).
Proof.
 intros [I [J [M N]]] [A [B [C D]]].
 split.
 - intros x X. change (cv g (cv f x)=x). now rewrite (A _ (int_map F X)), (I _ X).
 - split.
   + intros j V R. apply B; eauto using i_valid.
   + split.
     * intros i j U V X Y E. apply M; auto. apply C; eauto using i_valid.
     * intros t T R. destruct (D t T R) as [u [L [U E]]].
       destruct (N u L U) as [v [P [Q Q']]]. exists v. repeat split; auto.
       change (ci g (ci f v)=t). now rewrite Q'.
Qed.
Lemma iso_comp G H K f g (F:arrow G H f) (Z:arrow H K g) :
 iso G H f -> iso H K g -> iso G K (comp g f).
Proof.
 intros [a [A [[C D] [E L]]]] [b [B [[M N] [O P]]]].
 exists (comp a b). split; [exact (compose B A)|].
 unfold same,comp,unitmap,cv,ci in *; simpl in *.
 split; split; intros x X.
 - rewrite M; [apply C;auto|exact (v_live F x X)].
 - rewrite N; [apply D;auto|exact (i_valid F x X)].
 - rewrite E; [apply O;auto|exact (v_live B x X)].
 - rewrite L; [apply P;auto|exact (i_valid B x X)].
Qed.
Theorem lemma28 G H K f g (F:arrow G H f) (Z:arrow H K g) :
 arrow G K (comp g f) /\
 (strict G f -> strict H g -> strict G (comp g f)) /\
 (inclusion G H f -> inclusion H K g -> inclusion G K (comp g f)) /\
 (iso G H f -> iso H K g -> iso G K (comp g f)).
Proof.
 split; [exact (compose F Z)|]. split; [apply (strict_comp F)|].
 split; [apply (inclusion_comp F)|apply (iso_comp F Z)].
Qed.

(* Count a fibre via a duplicate-free list of all its incidences.
   A root mapped to an edge is omitted from the source side. *)
Definition counts (P:pin->Prop) (l:list pin) :=
 NoDup l /\ forall i, In i l <-> P i.
Definition retained f j := is_edge j \/ is_root (ci f j).
Definition preserving G H f :=
 forall x, live G x -> exists l r,
 counts (fun j=>valid G j /\ cv f (head G j)=cv f x /\ retained f j) l /\
 counts (fun i=>valid H i /\ head H i=cv f x) r /\ length l=length r.
Lemma noDup_images (f:pin->pin) l :
 NoDup l -> (forall x y, In x l -> In y l -> f x=f y -> x=y) ->
 NoDup (map f l).
Proof.
 induction 1 as [|x l A N IH]; simpl; intro H; constructor.
 - intro D. apply in_map_iff in D. destruct D as [y [E Y]].
   apply A. rewrite <- (H y x); simpl; auto.
 - apply IH. intros; apply H; simpl; auto.
Qed.
Lemma edge_stays G H f (F:arrow G H f) j : valid G j -> is_edge j -> is_edge (ci f j).
Proof. destruct j; intros V I; [rewrite (i_edge F V);exact Logic.I|contradiction]. Qed.
Theorem proposition21 G H f (O:graph_ok G) (F:arrow G H f) (W:weak G f)
 (M:preserving G H f) p : valid G p -> is_root p -> is_edge (ci f p) ->
 exists! d, valid G d /\ is_edge d /\ (exists a,label G (head G d)=inr a) /\ ci f d=ci f p.
Proof.
 intros V R E. destruct W as [I [J T]].
 destruct (M _ (head_in O p V)) as [l [r [[N A] [[_ B] D]]]].
 assert (L:NoDup (map (ci f) l)).
 { apply noDup_images; auto. intros i j X Y Z. apply A in X,Y.
   destruct X as [U [_ U']]. destruct Y as [V' [_ V'']].
   destruct i,j.
   - eapply edge17; [exact O|exact F|exact I|exact U|exact V'|exact Logic.I|exact Logic.I|exact Z].
   - destruct V'' as [Q|Q]; [contradiction|]. rewrite <- Z in Q.
     pose proof (edge_stays F _ U Logic.I) as P. destruct (ci f (Iedge u i)); contradiction.
   - destruct U' as [Q|Q]; [contradiction|]. rewrite Z in Q.
     pose proof (edge_stays F _ V' Logic.I) as P. destruct (ci f (Iedge u i)); contradiction.
   - apply J; auto; exact Logic.I. }
 assert (S:incl (map (ci f) l) r).
 { intros i X. apply in_map_iff in X. destruct X as [j [<- Y]].
   apply A in Y. destruct Y as [U [P _]]. apply B. split.
   - apply (i_valid F);auto.
   - rewrite (i_commute F _ U);auto. }
 assert (Q:In (ci f p) (map (ci f) l)).
 { apply (NoDup_length_incl (l':=r) L); auto.
   - now rewrite length_map,D.
   - apply B. split; [apply (i_valid F)|apply (i_commute F)];auto. }
 apply in_map_iff in Q. destruct Q as [j [C X]]. apply A in X.
 destruct X as [U [_ [Y|Y]]].
 - destruct (T j p U V Y R C) as [d P]. exists d. split; auto.
   intros e [Z [K [_ G']]]. destruct P as [P [P' [_ P'']]].
   eapply edge17; [exact O|exact F|exact I|exact P|exact Z|exact P'|exact K|congruence].
 - rewrite C in Y. destruct (ci f p); contradiction.
Qed.
