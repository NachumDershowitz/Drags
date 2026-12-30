(* A span of term-shaped drags with cocones but no weak pushout.
   g(u,u) <- g(x,y) -> g(f(v),v). Equal variables have distinct
   occurrence vertices. The binary g has label 0 and unary f label 1. *)
From Coq Require Import List Arith Lia.
Require Import Sharing Category.
Import ListNotations.
Set Implicit Arguments.

Definition arity a := match a with 0 => 2 | _ => 1 end.
Definition root0 x := match x with 0 => 1 | _ => 0 end.
Definition pair (distinct:bool) :=
 Graph [0;1;2]
   (fun x=>match x with 0=>inl 0 | _=>inr (if distinct then x else 0) end)
   (fun x=>match x with 0=>[1;2] | _=>[] end) root0.
Definition K := pair true.
Definition A := pair false.
Definition B := Graph [0;1;2;3]
   (fun x=>match x with 0=>inl 0 | 1=>inl 1 | _=>inr 0 end)
   (fun x=>match x with 0=>[1;2] | 1=>[3] | _=>[] end) root0.

Lemma pair_term d : covered_term arity (pair d).
Proof.
 split.
 - constructor.
   + change (NoDup [0;1;2]). repeat constructor; simpl; intuition discriminate.
   + intros [|x] y _; unfold live,verts,args; simpl; intuition.
   + intros [|x] a _ E; [discriminate|auto].
 - split.
   + intros [|x] a _ E; inversion E; reflexivity.
   + exists 0. split; [left;auto|]. split; [reflexivity|].
     intros v [<-|[<-|[<-|[]]]] N; [contradiction| |]; split; try reflexivity.
     * exists 0,0. split; [split; [left;auto|simpl;lia]|reflexivity].
     * exists 0,1. split; [split; [left;auto|simpl;lia]|reflexivity].
Qed.
Lemma B_term : covered_term arity B.
Proof.
 split.
 - constructor.
   + change (NoDup [0;1;2;3]). repeat constructor; simpl; intuition discriminate.
   + intros [|[|x]] y _; unfold live,verts,args; simpl; intuition.
   + intros [|[|x]] a _ E; try discriminate; auto.
 - split.
   + intros [|[|x]] a _ E; inversion E; reflexivity.
   + exists 0. split; [left;auto|]. split; [reflexivity|].
     intros v [<-|[<-|[<-|[<-|[]]]]] N; [contradiction| | |]; split; try reflexivity.
     * exists 0,0. split; [split; [left;auto|simpl;lia]|reflexivity].
     * exists 0,1. split; [split; [left;auto|simpl;lia]|reflexivity].
     * exists 1,0. split; [split; [right;left;auto|simpl;lia]|reflexivity].
Qed.

Lemma extends G H (o:graph_ok G) :
 (forall x, live G x -> live H x) ->
 (forall x, internal G x -> label H x=label G x /\ args H x=args G x) ->
 (forall x, roots G x=roots H x) ->
 (forall x y a, live G x -> live G y ->
    label G x=inr a -> label G y=inr a -> bisim H H x y) ->
 arrow G H unitmap.
Proof.
 intros L I R S. constructor.
 - exact L.
 - intros x X. change (label H x=label G x /\ args H x=map (fun z=>z) (args G x)).
   rewrite map_id. auto.
 - reflexivity.
 - intros [x i|x i] V; simpl.
   + rewrite (proj2 (I _ (edge_int o V))). destruct V; auto.
   + simpl. rewrite <- R. destruct V; auto.
 - intros [x i|x i] V; [|reflexivity].
   change (nth i (args H x) 0=nth i (args G x) 0).
   rewrite (proj2 (I _ (edge_int o V)));auto.
 - exact S.
Qed.
Lemma pair_ext H (o:graph_ok H) (L:forall x, live K x -> live H x)
    (R:forall x, roots H x=root0 x) (F:label H 0=inl 0) (D:args H 0=[1;2]) :
 arrow K H unitmap.
Proof.
 apply extends; [exact (proj1 (pair_term true))|exact L| | |].
 - intros [|x] [_ [a E]]; [split; assumption|discriminate].
 - intros x; symmetry; apply R.
 - intros [|x] [|y] a X Y E J; try discriminate. simpl in E,J.
   assert (x=y) by congruence. subst. apply bisim_refl; auto.
Qed.
Lemma legs : arrow K A unitmap /\ arrow K B unitmap.
Proof.
 split; apply pair_ext; try reflexivity.
 - exact (proj1 (pair_term false)).
 - auto. 
 - exact (proj1 B_term).
 - unfold live,verts;simpl;intuition.
Qed.
(* The test cocone has a long f-chain ending in a self-loop.
   Both 1 and 2 point to 3, then i points to min (i+1) (n+3). *)
Definition next n x := match x with 0|1 => 3 | _ => Nat.min (S x) (n+3) end.
Definition test n :=
 Graph (seq 0 (n+4))
  (fun x => match x with 0=>inl 0 | _=>inl 1 end)
  (fun x => match x with 0=>[1;2] | _=>[next n x] end) root0.
Lemma test_live n x : live (test n) x <-> x<=n+3.
Proof. change (In x (seq 0 (n+4)) <-> x<=n+3). rewrite in_seq. lia. Qed.
Lemma next_range n x : 0<next n x /\ next n x<=n+3.
Proof. destruct x as [|[|x]]; unfold next; lia. Qed.
Lemma test_object n : object arity (test n).
Proof.
 split.
 - constructor.
   + apply seq_NoDup.
   + intros [|x] y _ J; apply test_live.
     * destruct J as [<-|[<-|[]]]; lia.
     * destruct J as [<-|[]]. apply next_range.
   + intros [|x] a _ E; discriminate.
 - split.
   + intros [|x] a _ E; inversion E; reflexivity.
   + intros x X. left; split; auto. destruct x; eexists; reflexivity.
Qed.
Lemma test_bisim n x y : live (test n) x -> live (test n) y ->
   0<x -> 0<y -> bisim (test n) (test n) x y.
Proof.
 intros X Y U V.
 exists (fun i j=>0<i /\ i<=n+3 /\ 0<j /\ j<=n+3).
 split.
 - intros [|i] [|j] [I [A [J B']]]; try lia.
   split; [apply test_live;auto|]. split; [apply test_live;auto|].
   split; [reflexivity|].

   constructor; [|constructor].
   pose proof (next_range n (S i)). pose proof (next_range n (S j)). lia.
 - apply test_live in X,Y. lia.
Qed.
Lemma to_test n : arrow A (test n) unitmap /\ arrow B (test n) unitmap.
Proof.
 assert (U:forall x, live B x -> live (test n) x).
 { intros x [<-|[<-|[<-|[<-|[]]]]]; apply test_live;lia. }
 assert (V:forall x, live A x -> live (test n) x).
 { intros x [<-|[<-|[<-|[]]]]; apply test_live;lia. }
 split.
 - apply extends; [exact (proj1 (pair_term false))|auto| |reflexivity|].
   + intros [|x] [_ [a E]]; [split;reflexivity|discriminate].
   + intros [|x] [|y] a X Y E J; try discriminate. apply test_bisim; auto;lia.
 - apply extends; [exact (proj1 B_term)|auto| |reflexivity|].
   + intros [|[|x]] [_ [a E]]; try discriminate; split;reflexivity.
   + intros [|[|x]] [|[|y]] a X Y E J; try discriminate. apply test_bisim; auto;lia.
Qed.
Definition cocone P p q := object arity P /\ arrow A P p /\ arrow B P q /\
  same K (comp p unitmap) (comp q unitmap).
Definition weak_pushout P p q := cocone P p q /\
  forall H r s, cocone H r s ->
    exists h, arrow P H h /\ same A (comp h p) r /\ same B (comp h q) s.
Lemma test_cocone n : cocone (test n) unitmap unitmap.
Proof.
 destruct (to_test n) as [U V]. split; [apply test_object|].
 split; [exact U|]. split; [exact V|]. split; reflexivity.
Qed.

(* In a cocone the image b of the f vertex has a successor c,
   and b, the second child, and c are pairwise bisimilar. *)
Lemma forced P p q : cocone P p q ->
 label P (cv q 1)=inl 1 /\ args P (cv q 1)=[cv q 3] /\
 bisim P P (cv q 1) (cv q 2) /\ bisim P P (cv q 1) (cv q 3).
Proof.
 intros [_ [F [G [E _]]]].
 assert (Y:internal B 1) by (split;[right;left;auto|exists 1;auto]).
 destruct (v_internal G Y) as [L D].
 split; [exact L|]. split; [exact D|].
 assert (U:bisim P P (cv p 1) (cv p 2)).
 { eapply v_sprout with (a:=0); [exact F|right;left;auto|right;right;left;auto|reflexivity|reflexivity]. }
 change (forall x, live K x -> cv p x=cv q x) in E.
 rewrite E,E in U by (unfold live,verts;simpl;auto).
 split; [exact U|]. eapply bisim_trans; [exact U|].
 eapply v_sprout with (a:=0); [exact G|right;right;left;auto|right;right;right;left;auto|reflexivity|reflexivity].
Qed.

Lemma advance P b c x :
 label P b=inl 1 -> args P b=[c] -> bisim P P b c -> bisim P P b x ->
 internal P x /\ exists y, args P x=[y] /\ bisim P P b y.
Proof.
 intros L D U V. destruct (bisim_step V) as [_ [X [E W]]].
 split; [split;[exact X|exists 1;congruence]|].
 rewrite D in W. inversion W as [|u v l r F R C M];subst.
 inversion R;subst. exists v;split;[congruence|eapply bisim_trans;[exact U|exact F]].
Qed.
Lemma too_long P p q n h : cocone P p q ->
 arrow P (test n) h -> same B (comp h q) unitmap ->
 S n <= length (verts P).
Proof.
 intros W H [M _].
 destruct (forced W) as [L [D [U V]]].
 assert (paths:forall i, i<=n -> exists x, bisim P P (cv q 1) x /\ cv h x=i+2).
 { induction i as [|i IH];intro I.
   - exists (cv q 2). split; [exact U|].
     exact (M 2 (or_intror (or_intror (or_introl eq_refl)))).
   - destruct (IH ltac:(lia)) as [x [X E]].
     destruct (advance L D V X) as [A' [y [Y Z]]].
     exists y. split; [exact Z|].
     pose proof (proj2 (v_internal H A')) as Q. rewrite E,Y in Q.
     replace (i+2) with (S (S i)) in Q by lia.
     change ([Nat.min (S (S (S i))) (n+3)] = [cv h y]) in Q.
     rewrite Nat.min_l in Q by lia. injection Q as Q. lia. }
 assert (inc:incl (seq 2 (S n)) (map (cv h) (verts P))).
 { intros j J. apply in_seq in J. destruct (paths (j-2) ltac:(lia)) as [x [X E]].
   apply in_map_iff. exists x. split; [lia|exact (proj1 (proj2 (bisim_step X)))]. }
 pose proof (NoDup_incl_length (seq_NoDup _ _) inc) as N.
 rewrite length_seq,length_map in N. exact N.
Qed.
Theorem no_weak_pushout : ~ exists P p q, weak_pushout P p q.
Proof.
 intros [P [p [q [C W]]]].
 destruct (W _ _ _ (test_cocone (length (verts P)))) as [h [H [_ M]]].
 pose proof (too_long C H M). lia.
Qed.
(* Both legs are preserving inclusions and strict monomorphisms. *)
Definition at_vertex (x:nat) := match x with 0=>Iroot 0 0 | S i=>Iedge 0 i end.
Definition unique_on_K G :=
  forall x, live K x -> forall j, valid G j /\ head G j=x <-> j=at_vertex x.

Lemma pair_unique d : unique_on_K (pair d).
Proof.
 intros x X j. split.
 - destruct j as [[|u] i|[|u] i]; intros [[_ V] <-]; simpl in V; try lia.
   + destruct i as [|[|i]]; [reflexivity|reflexivity|lia].
   + destruct i; [reflexivity|lia].
 - intros ->. destruct X as [<-|[<-|[<-|[]]]];
     simpl; unfold live,verts; simpl; intuition lia.
Qed.
Lemma B_unique : unique_on_K B.
Proof.
 intros x X j. split.
 - destruct j as [[|[|u]] i|[|u] i]; intros [[_ V] <-]; simpl in V; try lia.
   + destruct i as [|[|i]]; [reflexivity|reflexivity|lia].
   + destruct i; [|lia]. destruct X as [X|[X|[X|[]]]]; discriminate.
   + destruct i; [reflexivity|lia].
 - intros ->. destruct X as [<-|[<-|[<-|[]]]];
     simpl; unfold live,verts; simpl; intuition lia.
Qed.
Lemma leg_properties H : unique_on_K H -> (forall x,roots H x=root0 x) ->
 strict K unitmap /\ inclusion K H unitmap /\ preserving K H unitmap.
Proof.
 intros U R. split; [split;intros x y _ _ E;exact E|].
 split.
 - split; [reflexivity|]. split; [intros j _ E;exact E|].
   split; [intros i j _ _ _ _ E;exact E|].
   intros [x i|x i] V E; [contradiction|]. destruct V as [_ I].
   rewrite R in I. destruct x; [|simpl in I;lia].
   exists (Iroot 0 i). split; [split;[left;auto|exact I]|split; [exact E|reflexivity]].
 - intros x X. exists [at_vertex x],[at_vertex x].
   assert (N:NoDup [at_vertex x]) by (constructor;[simpl;auto|constructor]).
   split.
   + split;[auto|]. intros j.
     assert (T:retained unitmap j) by (destruct j; [left|right];exact Logic.I).
     change (at_vertex x=j \/ False <-> valid K j /\ head K j=x /\ retained unitmap j).
     pose proof (@pair_unique true x X j) as Y. fold K in Y. split.
     * intros [E|[]]. destruct (proj2 Y (eq_sym E)) as [V J];auto.
     * intros [V [J Z]]. left;symmetry. apply Y;auto.
   + split; [|reflexivity]. split;[auto|]. intros j.
     change (at_vertex x=j \/ False <-> valid H j /\ head H j=x).
     rewrite (U _ X j). intuition congruence.
Qed.

Theorem counterexample :
 covered_term arity K /\ covered_term arity A /\ covered_term arity B /\
 arrow K A unitmap /\ arrow K B unitmap /\ strict K unitmap /\
 inclusion K A unitmap /\ inclusion K B unitmap /\
 preserving K A unitmap /\ preserving K B unitmap /\
 (exists P p q, cocone P p q) /\ ~ exists P p q, weak_pushout P p q.
Proof.
 destruct legs as [F G].
 destruct (leg_properties (pair_unique false) (fun _=>eq_refl)) as [S [I P]].
 destruct (leg_properties B_unique (fun _=>eq_refl)) as [_ [J Q]].
 split; [apply pair_term|]. split; [apply pair_term|]. split; [apply B_term|].
 split; [exact F|]. split; [exact G|]. split; [exact S|]. split; [exact I|].
 split; [exact J|]. split; [exact P|]. split; [exact Q|].
 split; [exists (test 0),unitmap,unitmap;apply test_cocone|exact no_weak_pushout].
Qed.
