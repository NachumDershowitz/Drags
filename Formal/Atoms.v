(* Theorem 69. Allocate two fresh sprout names per indexed edge. *)
Require Import Wiring.
From Coq Require Import List Arith Lia Bool.
Import ListNotations.
Set Implicit Arguments.

(* Number each exit once, in carrier order, and give its input head a
   decoder. The decoder need not distinguish equal heads. *)
Lemma allocate_segment (l:list nat) k :
 exists t:nat->nat, map t (seq k (length l))=l.
Proof.
 revert k. induction l as [|x l I]; intro k; [exists (fun _=>0); auto|].
 destruct (I (S k)) as [t T]. exists (fun y => if Nat.eq_dec y k then x else t y).
 simpl. destruct Nat.eq_dec; [|congruence]. f_equal. rewrite <- T at 2.
 apply map_ext_in. intros y Y. apply in_seq in Y. destruct Nat.eq_dec; lia.
Qed.

Lemma allocate_rows (l:list nat) (f:nat->list nat) k :
 NoDup l -> exists (P:nat->list nat) (t:nat->nat),
 flat_map P l=seq k (length (flat_map f l)) /\ forall x, In x l -> map t (P x)=f x.
Proof.
 intro U. revert k; induction U as [|x l N U I]; intro k.
 - exists (fun _=>[]),(fun _=>0). split; [auto|simpl;tauto].
 - destruct (I (k+length (f x))) as [P [t [F R]]].
   destruct (allocate_segment (f x) k) as [u A].
   exists (fun y=>if Nat.eq_dec y x then seq k (length (f x)) else P y),
     (fun z=>if Nat.ltb z (k+length (f x)) then u z else t z).
   split.
   + simpl. rewrite length_app,seq_app. destruct Nat.eq_dec;[|congruence]. f_equal.
     rewrite <- F. clear I U F R. induction l as [|y l J]; simpl; auto.
     simpl in N. destruct Nat.eq_dec; [tauto|]. rewrite J;tauto.
   + intro y; simpl. intros [<-|Y].
     * destruct Nat.eq_dec;[|congruence]. transitivity (map u (seq k (length (f x))));auto.
       apply map_ext_in. intros z Z. apply in_seq in Z.
       rewrite (proj2 (Nat.ltb_lt _ _) (proj2 Z));auto.
     * destruct Nat.eq_dec;[congruence|]. rewrite <- (R y Y). apply map_ext_in.
       intros z Z. assert (H:In z (flat_map P l)) by (apply in_flat_map; eauto).
       rewrite F in H. apply in_seq in H.
       rewrite (proj2 (Nat.ltb_ge _ _) (proj1 H));auto.
Qed.

Section Decompose.
Variables (d:Drag) (P:nat->list nat) (t:nat->nat) (k n:nat) (ar:nat->nat).
Hypotheses (G:Good ar d)
 (KO:forall x, In x (names d) -> x<k)
 (KL:forall x y, In x (names d) -> lbl d x=inr y -> y<k)
 (FL:flat_map P (names d)=seq k n)
 (Rows:forall x, In x (names d) -> map t (P x)=exits d x).
Let old := names d.
Let ps := seq k n.
Let qs := seq (k+n) n.
Let expand_nodes := old ++ ps ++ qs.
Let expand_lbl x : nat+nat := if x <? k then lbl d x else inr x.
Let expand_ex x := if x <? k then P x else [].
Let expand_rt x := if x <? k then pred d x + roots d x else if x <? k+n then 0 else 1.
Let s := mkDrag expand_nodes expand_lbl expand_ex expand_rt.
Let w : Board := fun x=>if x <? k then None else if x <? k+n then Some (x+n)
                       else if x <? k+n+n then Some (t (x-n)) else None.
Lemma cells x : In x (names s) <-> In x old \/ k <= x < k+n \/ k+n <= x < k+n+n.
Proof. change (In x (old ++ seq k n ++ seq (k+n) n) <-> In x old \/ k <= x < k+n \/ k+n <= x < k+n+n).
 rewrite !in_app_iff,!in_seq. tauto.
Qed.
Lemma Ps x : In x old -> incl (P x) ps.
Proof. unfold old,ps. intros A y Y. rewrite <- FL. apply in_flat_map; eauto. Qed.
Lemma map_hosts : map t ps = heads d.
Proof.
 unfold ps,heads. rewrite <- FL. revert Rows. generalize (names d) as l.
 intro l. induction l as [|x l IH]; intro Rows; simpl;auto.
 rewrite map_app,(Rows x (or_introl eq_refl)),IH; auto. intros z Z. apply Rows. now right.
Qed.
Lemma host_ok x : k <= x < k+n -> In (t x) old.
Proof.
 intro X. assert (H:In (t x) (map t ps)) by (apply in_map;apply in_seq;auto).
 rewrite map_hosts in H. apply in_flat_map in H. destruct H as [y [Y Z]].
 eapply closed; eauto.
Qed.
Lemma fresh_cells : NoDup expand_nodes.
Proof.
 unfold expand_nodes,old,ps,qs. apply NoDup_app; [apply G| |].
 - apply NoDup_app; try apply seq_NoDup. intros x X Y. apply in_seq in X,Y. lia.
 - intros x X Y. specialize (KO _ X). rewrite in_app_iff, !in_seq in Y. lia.
Qed.
Lemma ex_old x : In x old -> exits s x=P x.
Proof. intro X. change (expand_ex x = P x). unfold expand_ex. rewrite (proj2 (Nat.ltb_lt _ _) (KO _ X));auto. Qed.
Lemma ex_aux x : k<=x -> exits s x=[].
Proof. intro X. change (expand_ex x = []). unfold expand_ex. rewrite (proj2 (Nat.ltb_ge _ _) X);auto. Qed.
Lemma lbl_old x : In x old -> lbl s x=lbl d x.
Proof. intro X. change (expand_lbl x = lbl d x). unfold expand_lbl. rewrite (proj2 (Nat.ltb_lt _ _) (KO _ X));auto. Qed.
Lemma lbl_aux x : k<=x -> lbl s x=inr x.
Proof. intro X. change (expand_lbl x = inr x). unfold expand_lbl. rewrite (proj2 (Nat.ltb_ge _ _) X);auto. Qed.
Lemma expansion_wf : Good ar s.
Proof.
 constructor; [apply fresh_cells| |].
 - intros x X. apply cells in X. destruct X as [X|X].
   + rewrite (ex_old x X),(lbl_old x X), <- (shape G x X), <- (Rows x X). now rewrite length_map.
   + rewrite ex_aux,lbl_aux;auto;lia.
 - intros x y X Y. apply cells in X. destruct X as [X|X].
   + rewrite (ex_old x X) in Y. apply cells. right;left. apply in_seq; exact (Ps x X _ Y).
   + rewrite ex_aux in Y; [contradiction|lia].
Qed.
Lemma auxflat l : (forall x, In x l -> k<=x) -> flat_map (exits s) l=[].
Proof.
 induction l as [|x l I]; simpl;auto. intro H.
 rewrite ex_aux; [simpl; apply I;auto|auto].
Qed.
Lemma allheads : heads s=ps.
Proof.
 unfold heads. change (flat_map (exits s) (old ++ ps ++ qs)=ps).
 rewrite flat_map_app, (auxflat (ps ++ qs)).
 - rewrite app_nil_r. unfold old,ps. rewrite <- FL.
   assert (U:forall l, incl l old -> flat_map (exits s) l = flat_map P l).
   { induction l as [|x l I]; intro F; cbn [flat_map]; auto.
     rewrite ex_old; [rewrite I; auto; intros y Y;apply F; now right|apply F;now left]. }
   apply U;apply incl_refl.
 - intros x X. unfold ps,qs in X. rewrite in_app_iff,!in_seq in X. lia.
Qed.
Lemma wire_old x : x<k -> w x=None.
Proof. intros H. unfold w. rewrite (proj2 (Nat.ltb_lt _ _) H). auto. Qed.
Lemma wire_p x : k<=x<k+n -> w x=Some (x+n).
Proof. intros [A B]. unfold w. rewrite (proj2 (Nat.ltb_ge _ _) A),(proj2 (Nat.ltb_lt _ _) B). auto. Qed.
Lemma wire_q x : k<=x<k+n -> w (x+n)=Some (t x).
Proof.
 intros X. unfold w.
 rewrite (proj2 (Nat.ltb_ge _ _) (ltac:(lia):k<=x+n)),
 (proj2 (Nat.ltb_ge _ _) (ltac:(lia):k+n<=x+n)),
 (proj2 (Nat.ltb_lt _ _) (ltac:(lia):x+n<k+n+n)).
 replace (x+n-n) with x by lia. reflexivity.
Qed.
Lemma wire_cases x y : w x=Some y ->
 (k<=x<k+n /\ y=x+n) \/ (exists z, k<=z<k+n /\ x=z+n /\ y=t z).
Proof.
 intro E. unfold w in E. destruct (x <? k) eqn:A; [discriminate|apply Nat.ltb_ge in A].
 destruct (x <? k+n) eqn:B.
 - apply Nat.ltb_lt in B. left; split;[lia|congruence].
 - apply Nat.ltb_ge in B. destruct (x <? k+n+n) eqn:C; [|discriminate].
   apply Nat.ltb_lt in C. right. exists (x-n). repeat split; try lia;congruence.
Qed.
Lemma wire_typed : legal s w.
Proof.
 intros x y E. apply wire_cases in E.
 destruct E as [[X ->]|[z [Z [-> ->]]]].
 - split; [apply cells; tauto|]. split.
   + exists x. apply lbl_aux;lia.
   + apply cells. right;right;lia.
 - split; [apply cells;right;right;lia|]. split.
   + exists (z+n). apply lbl_aux;lia.
   + apply cells. left. now apply host_ok.
Qed.
Lemma path_cases x r : reaches w x r ->
 (k<=x<k+n /\ (r=x+n \/ r=t x)) \/ (exists z, k<=z<k+n /\ x=z+n /\ r=t z).
Proof.
 induction 1 as [x y E|x y z E R IH].
 - apply wire_cases in E. tauto.
 - apply wire_cases in E. destruct E as [[X ->]|[u [U [-> ->]]]].
   + destruct IH as [[J _]|[a [K [N ->]]]]; [lia|].
     replace a with x by lia. tauto.
   + pose proof (KO _ (host_ok U)). destruct IH as [[J _]|[a [K [N Z]]]]; lia.
Qed.
Lemma chain : chain_ok s w.
Proof.
 constructor; [exact wire_typed|]. intros x R.
 destruct (path_cases R) as [[X [E|E]]|[z [Z [T E]]]]; [lia| |].
 - pose proof (KO _ (host_ok X));lia.
 - pose proof (KO _ (host_ok Z));lia.
Qed.
Lemma resolves_p x : k<=x<k+n -> rho s w x=t x.
Proof.
 intro X. rewrite (rho_step x chain (wire_p X)),(rho_step _ chain (wire_q X)).
 apply unchanged,wire_old,KO,host_ok;auto.
Qed.
Lemma local_filter (l:list nat) (p q:nat->bool) :
 (forall x, In x l -> p x=q x) -> filter p l=filter q l.
Proof.
 induction l as [|x l I]; simpl;auto. intro H.
 rewrite (H x (or_introl eq_refl)),I; auto.
Qed.
Lemma debit_old r : r<k -> load s w r = pred d r.
Proof.
 intro Z. unfold load,pred. rewrite allheads, <- map_hosts, count_filter.
 f_equal. apply local_filter. intros x X. apply in_seq in X.
 apply equal_booleans. rewrite (anc_iff r x chain), (survivor_iff r x chain (wire_old Z)),
 (resolves_p X),Nat.eqb_eq. split; [tauto|]. intro H. split; auto.
 exists (x+n). apply wire_p;auto.
Qed.
Lemma debit_aux r : k<=r ->
 load s w r= count_occ Nat.eq_dec (map (fun x=>x+n) ps) r.
Proof.
 intro Z. unfold load. rewrite allheads, count_filter.
 f_equal. apply local_filter. intros x X. apply in_seq in X.
 apply equal_booleans. rewrite (anc_iff r x chain),Nat.eqb_eq.
 split.
 - intro R. pose proof (KO _ (host_ok X)).
   destruct (path_cases R) as [[Y [E|E]]|[z [U [V J]]]]; lia.
 - intro E. subst r. apply hit,wire_p;auto.
Qed.
Lemma aux_nodup : NoDup (map (fun x=>x+n) ps).
Proof.
 assert (H:NoDup ps) by apply seq_NoDup.
 induction H; simpl; constructor;auto.
 rewrite in_map_iff. intros [y [Y X]]. assert (y=x) by lia;congruence.
Qed.
Lemma capacity_all : capacity s w.
Proof.
 intro r. change (load s w r<=expand_rt r). unfold expand_rt.
 destruct (r <? k) eqn:E.
 - apply Nat.ltb_lt in E. rewrite debit_old;lia.
 - apply Nat.ltb_ge in E. rewrite (debit_aux E).
   destruct (r <? k+n) eqn:N.
   + apply Nat.ltb_lt in N. apply Nat.le_0_r.
     apply (proj1 (count_occ_not_In _ _ _)). rewrite in_map_iff.
     intros [x [Y X]]. apply in_seq in X. lia.
   + exact ((proj1 (NoDup_count_occ Nat.eq_dec _) aux_nodup) r).
Qed.
Lemma board : valid s w.
Proof. split; [exact chain|exact capacity_all]. Qed.
Lemma restore : same (wired s w) d.
Proof.
 assert (N:names (wired s w)=names d).
 { change (filter (keep w) (old ++ ps ++ qs)=old). rewrite filter_app.
   assert (A: filter (keep w) old=old).
   { assert (F:forall l, incl l old -> filter (keep w) l=l).
     { induction l as [|x l I]; simpl; auto. intro H. rewrite (proj2 (kept w x) (wire_old (KO _ (H x (or_introl eq_refl))))),I;auto. intros y Y;apply H;now right. }
     apply F;apply incl_refl. }
   assert (F:forall l, (forall x, In x l -> keep w x = false) -> filter (keep w) l=[]).
   { induction l as [|x l I]; simpl;auto. intro H. rewrite (H x (or_introl eq_refl)),I;auto. }
   rewrite A,F;[apply app_nil_r|].
   intros x X. unfold ps,qs in X. rewrite in_app_iff,!in_seq in X.
   apply keep_iff. destruct X as [X|X].
   - exists (x+n);apply wire_p;auto.
   - replace x with ((x-n)+n) by lia. exists (t (x-n)); apply wire_q;lia. }
 constructor; [exact N| | |]; intros x X; rewrite N in X.
 - apply lbl_old;auto.
 - change (map (rho s w) (exits s x)=exits d x).
   rewrite (ex_old x X), <- (Rows x X). apply map_ext_in.
   intros y Y. apply resolves_p, in_seq; exact (Ps x X y Y).
 - change (expand_rt x - load s w x = roots d x). unfold expand_rt.
   rewrite (proj2 (Nat.ltb_lt _ _) (KO x X)), (debit_old (KO x X)); lia.
Qed.

(* A partition into atoms can be specified without choosing an order for
   summation. Each internal vertex has its own star of distinct rootless
   ports whose labels are private. All residual sprouts are isolated and
   grouped by variable. No indexed edge can belong to two stars. *)
Definition star_partition (g:Drag) : Prop :=
 NoDup (heads g) /\
 forall p, In p (heads g) ->
  roots g p=0 /\ sprout g p /\ forall y, In y (names g) -> lbl g y=lbl g p -> y=p.
Definition apart (a b:Drag) : Prop :=
 (forall x, In x (names a) -> ~ In x (names b)) /\
 (forall x y z, In x (names a) -> In y (names b) ->
   lbl a x=inr z -> lbl b y<>inr z).
Definition crossing (a b:Drag) (v:Board) :=
 forall x y, v x=Some y ->
  (In x (names a) /\ In y (names b)) \/ (In x (names b) /\ In y (names a)).
Definition private (g:Drag) (v:Board) :=
 forall x y, dead v x -> In y (names g) -> lbl g y=lbl g x -> y=x.
Definition sum_apart (a b g:Drag) :=
 apart a b /\ union_data a b g /\
 (forall x, In x (names a) -> roots a x=roots g x) /\
 (forall x, In x (names b) -> roots b x=roots g x).
Let a := mkDrag (old ++ ps) expand_lbl expand_ex expand_rt.
Let b := mkDrag qs expand_lbl expand_ex expand_rt.
Lemma An x : In x (names a) <-> In x old \/ k<=x<k+n.
Proof. unfold a;cbn;unfold ps; rewrite in_app_iff,in_seq;tauto. Qed.
Lemma Bn x : In x (names b) <-> k+n<=x<k+n+n.
Proof. apply in_seq. Qed.
Lemma Sum : sum_apart a b s.
Proof.
 split.
 - split.
   + intros x X Y. rewrite An in X. rewrite Bn in Y.
     destruct X as [X|X]; [specialize (KO _ X)|];lia.
   + intros x y z X Y. change (lbl s x=inr z -> lbl s y<>inr z).
     rewrite An in X. rewrite Bn in Y. rewrite (lbl_aux (x:=y) (ltac:(lia))).
     destruct X as [X|X].
     * rewrite (lbl_old x X). intro E. specialize (KL x X E).
       intro H;injection H;lia.
     * rewrite (lbl_aux (x:=x) (ltac:(lia))). intros E F. injection E;injection F;lia.
 - split.
   + constructor.
     * intro x. rewrite cells,An,Bn. tauto.
     * intros x X;split;reflexivity.
     * intros x X;split;reflexivity.
   + split;intros;reflexivity.
Qed.
Lemma aux_private x y : k<=x -> In y (names s) -> lbl s y=lbl s x -> y=x.
Proof.
 intro X. rewrite cells,(lbl_aux X). intros [Y|Y].
 - rewrite (lbl_old y Y). intro E. specialize (KL y Y E);lia.
 - rewrite lbl_aux;[congruence|lia].
Qed.
Lemma stars_A : star_partition a.
Proof.
 assert (A:heads a=ps).
 { unfold heads. change (flat_map (exits s) (old ++ ps)=ps).
   pose proof allheads as E. unfold heads in E.
   change (flat_map (exits s) (old ++ ps ++ qs)=ps) in E.
   rewrite app_assoc,flat_map_app, (auxflat qs),app_nil_r in E; auto.
   intros x X;apply in_seq in X;lia. }
 unfold star_partition. rewrite A. split; [apply seq_NoDup|].
 intros x X. apply in_seq in X. split.
 - change (expand_rt x=0). unfold expand_rt.
   rewrite (proj2 (Nat.ltb_ge _ _) (proj1 X)),(proj2 (Nat.ltb_lt _ _) (proj2 X));auto.
 - split.
   + exists x. apply lbl_aux;lia.
   + intros y Y. apply aux_private;[lia|]. rewrite cells. apply An in Y. tauto.
Qed.
Lemma stars_B : star_partition b.
Proof.
 assert (A:heads b=[]).
 { change (flat_map (exits s) qs=[]). apply auxflat.
   intros x X;apply in_seq in X;lia. }
 unfold star_partition. rewrite A. split;[constructor|simpl;tauto].
Qed.
Lemma A_good : Good ar a.
Proof.
 constructor.
 - change (NoDup (old++ps)). apply NoDup_app.
   + apply G.
   + apply seq_NoDup.
   + intros x X Y. apply in_seq in Y. specialize (KO x X);lia.
 - intros x X. change (length (exits s x)=degree ar (lbl s x)).
   apply (shape expansion_wf). apply An in X. apply cells;tauto.
 - intros x y X Y. apply An in X. apply An. right.
   change (In y (exits s x)) in Y.
   destruct X as [X|X].
   + rewrite (ex_old x X) in Y. apply in_seq; exact (Ps x X y Y).
   + rewrite ex_aux in Y; [contradiction|lia].
Qed.
Lemma B_good : Good ar b.
Proof.
 constructor.
 - apply seq_NoDup.
 - intros x X. change (length (exits s x)=degree ar (lbl s x)).
   apply (shape expansion_wf). apply Bn in X. apply cells;tauto.
 - intros x y X Y. apply Bn in X. change (In y (exits s x)) in Y.
   rewrite ex_aux in Y; [contradiction|lia].
Qed.
Lemma through : crossing a b w.
Proof.
 intros x y E. rewrite !An,!Bn. destruct (wire_cases x E) as [[X ->]|[u [U [-> ->]]]].
 - left. split; [now right|lia].
 - right. split; [lia|left; apply host_ok;auto].
Qed.
Lemma fresh : private s w.
Proof.
 intros x y [z Z]. apply aux_private. destruct (wire_cases x Z) as [[X _]|[u [U [-> _]]]];lia.
Qed.
Definition decomposition arity (g:Drag) :=
 exists A B S W, Good arity A /\ Good arity B /\ Good arity S /\
 star_partition A /\ star_partition B /\ sum_apart A B S /\
 crossing A B W /\ private S W /\ valid S W /\ same (wired S W) g.
Lemma standard_decomposition : decomposition ar d.
Proof.
 exists a,b,s,w. split; [apply A_good|]. split;[apply B_good|].
 split;[apply expansion_wf|]. split;[apply stars_A|]. split;[apply stars_B|].
 split;[apply Sum|]. split;[apply through|]. split;[apply fresh|].
 split; [apply board|apply restore].
Qed.
End Decompose.

Definition tag (d:Drag) x := match lbl d x with inr y=>y | _ => 0 end.
Lemma high (l:list nat) : exists k, forall x, In x l -> x<k.
Proof.
 induction l as [|x l [k H]]; [exists 0; simpl;tauto|].
 exists (S x + k). intros y [<-|Y];[lia|specialize (H y Y);lia].
Qed.
Theorem Theorem69 ar d : Good ar d -> decomposition ar d.
Proof.
 intro G. destruct (high (names d ++ map (tag d) (names d))) as [k B].
 destruct (allocate_rows (exits d) k (unique G)) as [P [t [F R]]].
 eapply standard_decomposition; [apply G| | |exact F|exact R].
 - intros x X. apply B. apply in_or_app. now left.
 - intros x y X E. apply B. apply in_or_app. right. apply in_map_iff.
   exists x; split; auto. unfold tag; rewrite E;auto.
Qed.

(* The finite component partition implicit in star_partition. Empty parts
   are omitted. A key is either the central vertex of an atomic vertex
   or the common variable of an atomic set of isolated sprouts. *)
Definition Key := (nat + nat)%type.
Definition part_of (g:Drag) (i:Key) (x:nat) :=
 match i with
 | inl u => In u (names g) /\ internal g u /\ (x=u \/ In x (exits g u))
 | inr z => In x (names g) /\ lbl g x=inr z /\ ~In x (heads g)
 end.
Definition atom_keys (g:Drag) : list Key :=
 map inl (names g) ++ map (lbl g) (names g).
Definition atomic (g:Drag) (p:nat->Prop) :=
 (exists u, In u (names g) /\ internal g u /\
   (forall x, p x <-> x=u \/ In x (exits g u)) /\
   NoDup (exits g u) /\
   (forall x, In x (exits g u) ->
     sprout g x /\ roots g x=0 /\
     forall y, In y (exits g u) -> lbl g y=lbl g x -> y=x)) \/
 (exists z, (exists x, p x) /\
   (forall x, p x -> lbl g x=inr z /\ exits g x=[] /\ ~In x (heads g))).
Definition partitioned (g:Drag) :=
 (forall x, In x (names g) <-> exists i, In i (atom_keys g) /\ part_of g i x) /\
 (forall i x, part_of g i x -> atomic g (part_of g i)) /\
 (forall i x y, part_of g i x -> In y (exits g x) -> part_of g i y) /\
 (forall i j x, part_of g i x -> part_of g j x -> i=j) /\
 (forall i j x y z, part_of g i x -> part_of g j y ->
    lbl g x=inr z -> lbl g y=inr z -> i=j).
Lemma disjoint_flat left right (x:nat) :
 NoDup (left++right) -> In x left -> In x right -> False.
Proof.
 induction left as [|a l I]; simpl; [tauto|].
 intros H [E|Y] Z. 
 - subst a. apply NoDup_cons_iff in H. apply (proj1 H). apply in_or_app;auto.
 - apply I;auto. apply NoDup_cons_iff in H. tauto.
Qed.
Lemma owners l (f:nat->list nat) x y z : NoDup (flat_map f l) ->
 In x l -> In y l -> In z (f x) -> In z (f y) -> x=y.
Proof.
 induction l as [|a l I]; simpl; [tauto|].
 intros H [E|X] [F|Y] U V; [congruence| | |].
 - subst a. exfalso. eapply disjoint_flat; [exact H|exact U|]. apply in_flat_map; eauto.
 - subst a. exfalso. eapply disjoint_flat; [exact H|exact V|]. apply in_flat_map; eauto.
 - apply I;auto. eapply NoDup_app_remove_l;exact H.
Qed.
Lemma row_nodup l (f:nat->list nat) x : NoDup (flat_map f l) -> In x l -> NoDup (f x).
Proof.
 induction l as [|a l I]; simpl; [tauto|]. intros H [<-|X].
 - eapply NoDup_app_remove_r; exact H.
 - apply I;auto. eapply NoDup_app_remove_l;exact H.
Qed.

Section Blocks.
Variables (g:Drag) (ar:nat->nat).
Hypotheses (G:Good ar g) (S:star_partition g).
Lemma no_exit x : In x (names g) -> sprout g x -> exits g x=[].
Proof.
 intros X [v H]. apply length_zero_iff_nil. rewrite (shape G x X),H;auto.
Qed.
Lemma entered x y : In x (names g) -> In y (exits g x) -> In y (heads g).
Proof. intros X Y. apply in_flat_map. eauto. Qed.
Lemma name_in i x : part_of g i x -> In x (names g).
Proof.
 destruct i as [u|z]; simpl.
 - intros [U [_ [->|H]]]; auto. eapply closed; eauto.
 - tauto.
Qed.
Lemma piece_covers x : In x (names g) <-> exists i, In i (atom_keys g) /\ part_of g i x.
Proof.
 split; [|intros [i [_ H]]; now apply (name_in i x)].
 intro X. destruct (lbl g x) as [f|z] eqn:E.
 - exists (inl x). split.
   + apply in_or_app;left. apply in_map;auto.
   + simpl. split;auto. split;[exists f;auto|tauto].
 - destruct (in_dec Nat.eq_dec x (heads g)) as [H|N].
   + apply in_flat_map in H. destruct H as [u [U Y]].
     exists (inl u). split; [apply in_or_app;left;apply in_map;auto|].
     simpl. split;auto. split;[|tauto].
     destruct (lbl g u) as [a|b] eqn:L.
     * exists a;auto.
     * assert (K: sprout g u) by (exists b;auto). rewrite (no_exit U K) in Y; contradiction.
   + exists (inr z). split;[apply in_or_app;right; rewrite <- E; apply in_map;auto|].
     simpl. auto.
Qed.
Lemma piece_atomic i x : part_of g i x -> atomic g (part_of g i).
Proof.
 destruct i as [u|z]; intro H.
 - destruct H as [U [I _]]. left. exists u. split;auto. split;auto. split.
   + intro y. simpl. tauto.
   + split;[exact (row_nodup (names g) (exits g) u (proj1 S) U)|].
     intros p P. destruct (proj2 S p (entered u p U P)) as [R [B K]].
     split;auto. split;auto. intros y Y L. apply K;auto. eapply closed;eauto.
 - right. exists z. split; [exists x;auto|]. intros y [Y [V N]]. split;auto. split;auto.
   apply no_exit;auto. exists z;auto.
Qed.
Lemma piece_closed i x y : part_of g i x -> In y (exits g x) -> part_of g i y.
Proof.
 intros H Y. pose proof (name_in i x H) as X.
 destruct i as [u|z].
 - destruct H as [U [I [->|A]]]; [simpl;auto|].
   destruct (proj2 S x (entered u x U A)) as [_ [B _]].
   rewrite (no_exit X B) in Y. contradiction.
 - destruct H as [_ [L _]]. assert (K:sprout g x) by (exists z;auto).
   rewrite (no_exit X K) in Y. contradiction.
Qed.
Lemma piece_unique i j x : part_of g i x -> part_of g j x -> i=j.
Proof.
 destruct i as [u|z],j as [v|t].
 - intros [U [I [A|A]]] [V [J [B|B]]].
   + congruence.
   + destruct (proj2 S x (entered v x V B)) as [_ [[b F] _]]. destruct I; congruence.
   + destruct (proj2 S x (entered u x U A)) as [_ [[b F] _]]. destruct J; congruence.
   + f_equal. exact (owners (names g) (exits g) u v x (proj1 S) U V A B).
 - intros [U [[f F] [A|A]]] [X [E N]];[congruence|].
   exfalso. exact (N (entered u x U A)).
 - intros [X [E N]] [V [[f F] [B|B]]];[congruence|].
   exfalso. exact (N (entered v x V B)).
 - intros [_ [E _]] [_ [F _]]. congruence.
Qed.
Lemma port_uniq x y : In x (heads g) -> In y (names g) -> lbl g y=lbl g x -> y=x.
Proof. intros H. exact (proj2 (proj2 (proj2 S x H)) y). Qed.
Lemma piece_variable i j x y z : part_of g i x -> part_of g j y ->
 lbl g x=inr z -> lbl g y=inr z -> i=j.
Proof.
 intros H K E F. pose proof (name_in i x H) as X. pose proof (name_in j y K) as Y.
 destruct (in_dec Nat.eq_dec x (heads g)) as [A|N].
 - assert (y=x) by (apply port_uniq;auto;congruence). subst y. eapply piece_unique; eauto.
 - destruct (in_dec Nat.eq_dec y (heads g)) as [B|M].
   + assert (x=y) by (apply port_uniq;auto;congruence). subst y. eapply piece_unique;eauto.
   + transitivity (inr z:Key).
     * eapply piece_unique;[exact H|simpl;auto].
     * eapply piece_unique;[|exact K]. simpl;auto.
Qed.
Theorem partition_certificate : partitioned g.
Proof.
 split;[apply piece_covers|]. split;[apply piece_atomic|].
 split;[apply piece_closed|]. split;[apply piece_unique|]. apply piece_variable.
Qed.
End Blocks.

(* Existence of a product of two finite disjoint sums of atoms.
   Each block is a subgraph: membership is closed under successors.
   Both vertex names and variables determine their block uniquely. *)
Theorem atomic_decomposition ar d : Good ar d ->
 exists A B S W, Good ar A /\ Good ar B /\ Good ar S /\
 partitioned A /\ partitioned B /\ sum_apart A B S /\
 crossing A B W /\ private S W /\ valid S W /\ same (wired S W) d.
Proof.
 intro G. destruct (Theorem69 G) as (A & B & S & W & GA & GB & GS & PA & PB & Z).
 exists A,B,S,W. split;auto. split;auto. split;auto.
 split;[exact (partition_certificate GA PA)|].
 split;[exact (partition_certificate GB PB)|exact Z].
Qed.
