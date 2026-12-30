(* The finite combinatorial part of Lemma 91. Identifiers distinguish
   copies even when their graphs coincide. An eligible copy has retained
   an allowed multiplicity. The ambient family is fixed throughout. *)
From Coq Require Import List Arith Bool Lia Permutation.
Import ListNotations.
Set Implicit Arguments.
Section Covers.
Variable positions : list nat.
Variable hit : nat -> nat -> bool.
Definition covers (s:list nat) := forall i, In i positions ->
 exists c, In c s /\ hit c i=true.
Definition coverb s := forallb (fun i=>existsb (fun c=>hit c i) s) positions.
Lemma cover_ok s : coverb s=true <-> covers s.
Proof.
 unfold coverb,covers. rewrite forallb_forall. split; intros H i L;
 specialize (H i L); now rewrite existsb_exists in *.
Qed.
Definition omit a (s:list nat) := filter (fun b=>negb (Nat.eqb b a)) s.
Lemma in_omit x a s : In x (omit a s) <-> In x s /\ x<>a.
Proof. unfold omit. now rewrite filter_In,negb_true_iff,Nat.eqb_neq. Qed.
Definition minimal s := covers s /\ forall c, In c s -> ~covers (omit c s).
Lemma extract_minimal n s : length s<=n -> covers s -> NoDup s ->
 exists b, incl b s /\ NoDup b /\ minimal b.
Proof.
 revert s. induction n as [|n IH]; intros s N C D.
 - destruct s; [exists []; repeat split;auto; try apply incl_refl; intros;contradiction|simpl in N;lia].
 - destruct (existsb (fun a=>coverb (omit a s)) s) eqn:E.
   + apply existsb_exists in E. destruct E as [a [A B]]. apply cover_ok in B.
     assert (J:incl (omit a s) s) by (intros x X; apply in_omit in X; tauto).
     assert (P:NoDup (a::omit a s)).
     { constructor; [rewrite in_omit;tauto|apply NoDup_filter; auto]. }
     assert (Q:incl (a::omit a s) s).
     { intros x [->|H]; [auto|auto]. }
     pose proof (NoDup_incl_length P Q) as K. simpl in K.
     destruct (IH (omit a s) ltac:(lia) B (NoDup_filter _ D)) as [b [I W]].
     exists b. split; [eapply incl_tran;eauto|assumption].
   + exists s. split; [apply incl_refl|]. split; auto.
     split; auto. intros c A H.
     assert (T:existsb (fun a=>coverb (omit a s)) s=true).
     { apply existsb_exists. exists c. split; [exact A|apply cover_ok;auto]. }
     congruence.
Qed.
Definition witness (s:list nat) i :=
 match find (fun c=>hit c i) s with Some c=>c | None=>0 end.
Lemma witness_correct s i : covers s -> In i positions ->
 In (witness s i) s /\ hit (witness s i) i=true.
Proof.
 intros C I. unfold witness. destruct (find _ s) eqn:E.
 - apply find_some in E;auto.
 - destruct (C i I) as [c [A B]]. pose proof (find_none _ _ E c A) as N. congruence.
Qed.
Lemma minimal_size s : minimal s -> NoDup s -> length s <= length positions.
Proof.
 intros [C M] D.
 assert (K:incl s (map (witness s) positions)).
 { intros c U. destruct (in_dec Nat.eq_dec c (map (witness s) positions)) as [Y|N];auto.
   exfalso. apply (M c U). intros i I. destruct (witness_correct i C I) as [A B].
   exists (witness s i). split; auto. apply in_omit. split;auto.
   intro E. apply N. rewrite <- E; apply in_map; auto. }
 pose proof (NoDup_incl_length D K) as H. now rewrite length_map in H.
Qed.
End Covers.

(* Conversion on sums of the chosen copies. Each pair (c,false) denotes
   the left summand of c, (c,true) the right. The relation describes
   endpoints only. Intermediate conversions may use arbitrary drags. *)
Definition side (b:bool) (s:list nat) := map (fun i=>(i,b)) s.
Definition ids (l:list (nat*bool)) := map fst l.
Lemma side_ids b s : ids (side b s)=s.
Proof. unfold ids,side. rewrite map_map. apply map_id. Qed.
Section Protocol.
Variable U : list nat.
Definition legal s := incl s U /\ NoDup s.
Variable conv : list (nat*bool) -> list (nat*bool) -> Prop.
Record stable : Prop := {
 c_perm : forall a b, Permutation a b -> conv a b;
 c_sym : forall a b, conv a b -> conv b a;
 c_trans : forall a b c, conv a b -> conv b c -> conv a c;
 c_add : forall a b t, conv a b -> ids a=ids b -> legal (ids (a++t)) -> conv (a++t) (b++t)
}.
Variable law : stable.
Definition converts s := conv (side false s) (side true s).
Lemma stable_suffix a b t :
 conv a b -> ids a=ids b -> legal (ids (t++a)) -> conv (t++a) (t++b).
Proof.
 intros C E [L N].
 eapply (c_trans law); [apply (c_perm law);apply Permutation_app_comm|].
 eapply (c_trans law); [|apply (c_perm law);apply Permutation_app_comm].
 apply (c_add law);auto.
 assert (P:Permutation (ids (t++a)) (ids (a++t))) by
  (apply Permutation_map;apply Permutation_app_comm).
 split; [|eapply Permutation_NoDup;eauto].
 intros x A; apply L; eapply Permutation_in; [apply Permutation_sym;exact P|exact A].
Qed.
Lemma add_legal a r :
 legal (a::r) -> legal r.
Proof. intros [L N]. inversion N;split;auto. intros z I;apply L;simpl;auto. Qed.
Lemma converts_permute s t : Permutation s t -> converts s -> converts t.
Proof.
 intros P C. unfold converts in *.
 eapply (c_trans law); [|eapply (c_trans law); [exact C|apply (c_perm law);now apply Permutation_map]].
 apply (c_perm law). apply Permutation_map; now symmetry.
Qed.
Lemma restore b a :
 legal (a::b) -> converts b -> converts (a::b) ->
 conv ((a,false)::side false b) ((a,true)::side false b).
Proof.
 intros L B T. eapply (c_trans law); [exact T|].
 apply (c_sym law).
 apply (stable_suffix (a:=side false b) (b:=side true b) [(a,true)]); [exact B|now rewrite !side_ids|].
 unfold ids. rewrite map_app. change (legal (a::ids (side false b))).
 now rewrite side_ids.
Qed.
Lemma move_legal s t : Permutation s t -> legal s -> legal t.
Proof.
 intros P [K D]; split; [|eapply Permutation_NoDup;eauto].
 intros x A; apply K; eapply Permutation_in;[apply Permutation_sym;exact P|auto].
Qed.
Lemma ids_app a b : ids (a++b)=ids a++ids b.
Proof. apply map_app. Qed.
Lemma side_app b a r : side b (a++r)=side b a++side b r.
Proof. apply map_app. Qed.
Lemma extend_minimal b rest :
 legal (rest++b) -> converts b ->
 (forall a, In a rest -> converts (a::b)) -> converts (rest++b).
Proof.
 induction rest as [|a r IH]; simpl; intros L B Extra; auto.
 assert (P:Permutation (a::r++b) ((a::b)++r)).
 { apply perm_skip;apply Permutation_app_comm. }
 pose proof (move_legal P L) as big.
 assert (small:legal (a::b)).
 { destruct big as [K D]; split.
   - intros x A;apply K; apply in_or_app;auto.
   - now apply NoDup_app_remove_r in D. }
 specialize (IH (add_legal L) B ltac:(eauto)).
 assert (first:conv ((a,false)::side false b) ((a,true)::side false b)).
 { apply restore; auto. }
 apply (converts_permute (Permutation_sym P)).
 unfold converts. rewrite !side_app.
 eapply (c_trans law) with (b:=((a,true)::side false b)++side false r).
 - apply (c_add law); [exact first|reflexivity|].
   rewrite ids_app,!side_ids. exact big.
 - pose proof (converts_permute (Permutation_app_comm r b) IH) as IH'.
   change (conv ([(a,true)]++(side false b++side false r))
                ([(a,true)]++(side true b++side true r))).
   rewrite <- !side_app.
   apply (stable_suffix (a:=side false (b++r)) (b:=side true (b++r)) [(a,true)]).
   + exact IH'.
   + now rewrite !side_ids.
   + rewrite ids_app,side_ids; exact big.
Qed.
(* The empty-position case is handled by independent singletons. *)
Lemma singletons s : legal s -> (forall x, In x s -> converts [x]) -> converts s.
Proof.
 induction s as [|a r IH];intros D H.
 - apply (c_perm law);constructor.
 - change (converts ([a]++r)). unfold converts;rewrite !side_app.
   eapply (c_trans law) with (b:=side true [a]++side false r).
   + apply (c_add law);[apply H;simpl;auto|reflexivity|rewrite ids_app,!side_ids;exact D].
   + apply (stable_suffix (a:=side false r) (b:=side true r) (side true [a])).
     * apply IH; [exact (add_legal D)|]. intros; apply H;simpl;auto.
     * now rewrite !side_ids.
     * rewrite ids_app,!side_ids;exact D.
Qed.
Definition restof (s:list nat) := filter (fun x => if in_dec Nat.eq_dec x s then false else true) U.
Lemma rest_spec s x : In x (restof s) <-> In x U /\ ~ In x s.
Proof. unfold restof. rewrite filter_In. destruct (in_dec Nat.eq_dec x s); intuition discriminate. Qed.
Theorem cover_conversion ps hit (eligible:list nat)
 (distinct:NoDup U) (inside:incl eligible U) (covered:covers ps hit eligible)
 (test:forall b, incl b eligible -> NoDup b -> minimal ps hit b ->
   length b<=length ps -> converts b /\
   forall a, In a U -> ~In a b -> length (a::b)<=S (length ps) -> converts (a::b))
 (uniq:NoDup eligible) : converts U.
Proof.
 destruct (extract_minimal (n:=length eligible) (Nat.le_refl _) covered uniq) as [b [I [D M]]].
 pose proof (minimal_size M D) as size.
 destruct (test b I D M size) as [base extra].
 assert (P:Permutation (restof b ++ b) U).
 { apply NoDup_Permutation; auto.
   - apply NoDup_app; [apply NoDup_filter;auto|exact D|].
     intros x X. apply rest_spec in X; tauto.
   - intro x. rewrite in_app_iff,rest_spec. destruct (in_dec Nat.eq_dec x b);intuition. }
 apply (converts_permute P). apply extend_minimal;auto.
 - eapply move_legal;[apply Permutation_sym;exact P|split;auto;apply incl_refl].
 - intros a A. apply rest_spec in A. apply extra; simpl;intuition lia.
Qed.
End Protocol.
