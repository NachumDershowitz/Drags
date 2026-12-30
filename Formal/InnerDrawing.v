(* Rendering any single layer with pointwise equivalent redirections.
   The chosen carrier is that of the product itself. *)
From Coq Require Import List Arith Lia.
Require Import Sharing Indexed RootMaps Interface Frames Single.
Set Implicit Arguments.
Definition place (D:named) C W (a:address) x :=
 keep W x=true /\ ((live C x /\ a=inr x) \/ (rooted D x /\ a=inl (name D x))).
Definition address_of (D:named) C x : address :=
 if in_dec Nat.eq_dec x (verts C) then inr x else inl (name D x).
Definition right_place D C W P x a :=
 exists t,place D C W a t /\ bisim P P x t.
Definition own_chart (D:named) := Build_chart (fun _ x=>x) (fun _ x=>x) (seek D).
Lemma place_locate (D:named) C W a x (J:place D C W a x) i :
 locate (own_chart D) i a=x.
Proof. destruct J as [_ [[Y ->]|[Y ->]]];simpl;auto. now apply lookup. Qed.
Lemma place_address (D:named) C G W a x (B:board_ok D C G W) (J:place D C W a x) :
 address_of D C x=a.
Proof.
 unfold address_of. destruct J as [_ [[Y ->]|[Y ->]]];destruct in_dec;auto.
 - contradiction (n Y).
 - exfalso. exact (separate (proj1 B) (proj1 (proj2 B)) x (proj1 Y) i).
Qed.
Lemma product_live (D P:named) C G W (B:board_ok D C G W) (O:graph_of P=output G W) x :
 live P x <-> live G x /\ keep W x=true.
Proof. rewrite O;apply output_live. Qed.
Lemma product_budget (D P:named) C G W (B:board_ok D C G W) (O:graph_of P=output G W) x :
 live D x -> roots P x<=roots D x.
Proof.
 intro X. rewrite O,(proj1 (proj2 (proj1 (proj2 (proj1 B)) x X))).
 change (roots G x-Wiring.load G W x<=roots G x). lia.
Qed.
Lemma rooted_place (D P:named) C G W (B:board_ok D C G W) (O:graph_of P=output G W) x :
 rooted P x -> place D C W (address_of D C x) x.
Proof.
 intros [X A]. rewrite O in X;apply output_live in X. destruct X as [X Y].
 split;auto. unfold address_of. destruct in_dec;[left;auto|].
 destruct (part_cases (proj1 B) x X) as [Z|Z];[|contradiction].
 right. split;auto. split;auto. pose proof (@product_budget D P C G W B O x Z);lia.
Qed.

Record depicts (f:plan) (D P:named) C G W (next:nat->address) : Prop := {
 count_one : count f=1;
 board_side : board_ok D C G W;
 product_side : graph_of P=output G W;
 deletion : forall x, live D x -> retained f (label D x)=keep W x;
 beyond : forall x, outside f 0 x <-> live C x /\ keep W x=true;
 outside_label : forall x, mark f 0 x=label C x;
 outside_args : forall x, successors f 0 x=map next (args C x);
 outside_lands : forall x,live C x -> right_place D C W P (resolve G W x) (next x);
 chosen_lands : forall x a, live D x -> label D x=inr a -> remove_label f a=true ->
     right_place D C W P (resolve G W x) (redirect f 0 a);
 root_prescribed : forall x,rooted P x -> exists a,
     register f (name P x)=Some (a,roots P x) /\ place D C W a x;
 root_exact : forall n a k,register f n=Some (a,k) -> exists x,
     place D C W a x /\ rooted P x /\ name P x=n /\ roots P x=k
}.

Section Render.
Context {f:plan} {D P:named} {C G:graph} {W:board} {next:nat->address}.
Variable R:depicts f D P C G W next.
Hypothesis c:graph_ok C.
Let B:=board_side R.
Let S:=proj1 B.
Let g:=proj1 (proj2 B).
Let O:=product_side R.
Let ch:=own_chart D.
Lemma valid_landing a x : place D C W a x -> valid_address f D 0 a.
Proof.
 intros [K [[X ->]|[X ->]]];simpl.
 - apply (beyond R);auto.
 - exists x. split;auto. split;auto. rewrite (deletion R x (proj1 X));auto.
Qed.
Definition repoint x :=
 if in_dec Nat.eq_dec x (verts C) then locate ch 0 (next x) else route f D ch 0 x.
Lemma repoint_in x (X:live D x) : repoint x=route f D ch 0 x.
Proof. unfold repoint. destruct in_dec;auto. exfalso. exact (separate S g x X i). Qed.
Lemma repoint_out x (X:live C x) : repoint x=locate ch 0 (next x).
Proof. unfold repoint. destruct in_dec;auto. contradiction (n X). Qed.
Lemma repoint_eq x : live G x -> bisim P P (resolve G W x) (repoint x).
Proof.
 intros X. destruct (part_cases S x X) as [U|U].
 - rewrite (repoint_in x U). pose proof (deletion R x U) as K.
   unfold route. destruct (label D x) as [a|a] eqn:L.
   + assert (Y:keep W x=true) by (symmetry;exact K).
     rewrite (resolve_id _ _ _ Y);apply bisim_refl;[apply well|rewrite O;apply output_live;auto].
   + destruct (remove_label f a) eqn:M.
     * destruct (chosen_lands R x U L M) as [t [T J]].
       unfold ch. now rewrite (place_locate T).
     * unfold retained in K. rewrite M in K.
       assert (Y:keep W x=true) by (symmetry;exact K).
       rewrite (resolve_id _ _ _ Y);apply bisim_refl;[apply well|rewrite O;apply output_live;auto].
 - rewrite (repoint_out x U). destruct (outside_lands R x U) as [t [T J]].
   unfold ch. now rewrite (place_locate T).
Qed.
Definition altered := Graph (verts P) (label P)
 (fun x=>map repoint (args G x)) (roots P).
Lemma altered_ok : graph_ok altered.
Proof.
 constructor.
 - exact (once (well P)).
 - intros x y X Y. apply in_map_iff in Y. destruct Y as [z [<- Z]].
   change (live P x) in X. rewrite O in X;apply output_live in X.
   exact (proj1 (proj2 (bisim_step (repoint_eq z (closed_args g x z (proj1 X) Z))))).
 - intros x a X L. change (live P x) in X. change (label P x=inr a) in L.
   rewrite O in X,L. apply output_live in X.
   change (map repoint (args G x)=nil). rewrite (leaf g x (proj1 X) L);auto.
Qed.
Definition rendered := @Named altered (name P) altered_ok (distinct P).
Lemma paired_args x : live P x -> Forall2 (bisim P P) (args P x) (args rendered x).
Proof.
 intro X. rewrite O in X. apply output_live in X.
 change (Forall2 (bisim P P) (args P x) (map repoint (args G x))).
 assert (J:args P x=map (resolve G W) (args G x)) by (rewrite O;reflexivity).
 rewrite J. assert (Y:forall y,In y (args G x) -> live G y)
   by (intros;exact (closed_args g x y (proj1 X) H)).
 revert Y. generalize (args G x). intros l. induction l as [|y l IH];intros Y;simpl;constructor.
 - apply repoint_eq;apply Y;simpl;auto.
 - apply IH;intros;apply Y;simpl;auto.
Qed.
Lemma cross_sim : simulation P rendered (bisim P P).
Proof.
 intros x y J. destruct (bisim_step J) as [X [Y [L A]]].
 split;auto. split;[exact Y|]. split;[exact L|].
 eapply all_mono;[|exact (all_chain A (paired_args y Y))].
 intros a b [t [T U]]. eapply bisim_trans;eauto.
Qed.
Lemma altered_indexed : indexed P rendered.
Proof.
 assert (M:forall x,live P x -> bisim P rendered x x).
 { intros x X. exists (bisim P P). split;[exact cross_sim|exact (bisim_refl (well P) _ X)]. }
 split;[split;intros x X;exists x;now apply M|]. split.
 - exact (proj1 (proj2 (named_refl P))).
 - intros x y J. exists (bisim P P). split;[exact cross_sim|].
   exact (proj2 (proj2 (named_refl P)) x y J).
Qed.
Lemma rendered_inside x : live D x -> retained f (label D x)=true ->
 live rendered x /\ label rendered x=label D x /\
 args rendered x=map (route f D ch 0) (args D x).
Proof.
 intros X K. rewrite (deletion R _ X) in K.
 destruct (part_left S x X) as [Y Z].
 split;[change (live P x);rewrite O;apply output_live;auto|].
 split;[change (label P x=label D x);rewrite O;exact Z|].
 pose proof (proj2 (proj2 (proj1 (proj2 S) x X))) as L. rewrite map_id in L.
 change (args rendered x) with (map repoint (args G x)). rewrite <- L. apply map_ext_in.
 intros y T. apply repoint_in. exact (closed_args (well D) _ _ X T).
Qed.
Lemma rendered_outside z : outside f 0 z ->
 live rendered z /\ label rendered z=mark f 0 z /\
 args rendered z=map (locate ch 0) (successors f 0 z) /\
 (forall a,In a (successors f 0 z) -> valid_address f D 0 a).
Proof.
 intro X;apply (beyond R) in X. destruct X as [Z K].
 destruct (part_right S z Z) as [Y M].
 split;[change (live P z);rewrite O;apply output_live;auto|].
 split;[rewrite (outside_label R);change (label P z=label C z);rewrite O;exact M|].
 pose proof (proj2 (proj2 (proj2 (proj2 S) z Z))) as L. rewrite map_id in L.
 rewrite (outside_args R),map_map.
 split.
 - change (args rendered z) with (map repoint (args G z)). rewrite <- L. apply map_ext_in.
   intros y T;apply repoint_out. exact (closed_args c z y Z T).
 - intros a A. apply in_map_iff in A. destruct A as [y [<- I]].
   destruct (outside_lands R y (closed_args c _ _ Z I)) as [t [T _]].
   exact (valid_landing T).
Qed.
Lemma realized : renders f D rendered ch.
Proof.
 assert (one:forall i,i<count f -> i=0) by (pose proof (count_one R);lia).
 constructor.
 - intros x X;apply lookup;auto.
 - intros i a I [x [X L]] K. rewrite (one _ I).
   destruct (chosen_lands R x (incoming_live (well D) x X) L K) as [t [T _]].
   exact (valid_landing T).
 - intros i x I. rewrite (one _ I);exact (rendered_inside x).
 - intros i x I. rewrite (one _ I);exact (rendered_outside x).
 - intros x X. exists 0;split;[apply nonempty|].
   change (live P x) in X. rewrite O in X;apply output_live in X.
   destruct (part_cases S x (proj1 X)) as [H|H].
   + left;exists x. split;auto. rewrite (deletion R x H);split;[apply X|reflexivity].
   + right;exists x. split;[apply (beyond R);tauto|reflexivity].
 - intros x X. destruct (root_prescribed R X) as [a [J T]].
   exists a. split;[exact J|exact (place_locate T 0)].
 - intros n a k M. destruct (root_exact R _ M) as [x [T [X [Y Z]]]].
   unfold ch. rewrite (place_locate T 0). split;[exact (valid_landing T)|].
   exact (conj X (conj Y Z)).
Qed.
Lemma embedded : embeds f D ch.
Proof.
 intros i j a b [I A] [J U] L. pose proof (count_one R). split;[lia|].
 destruct a as [x|x],b as [y|y];simpl in L,A,U; subst y;auto.
 - exfalso. assert (j=0) by lia. subst j. apply (beyond R) in U.
   exact (separate S g x (proj1 A) (proj1 U)).
 - exfalso. assert (i=0) by lia. subst i. apply (beyond R) in A.
   exact (separate S g x (proj1 U) (proj1 A)).
Qed.
Lemma limited : limits f D.
Proof.
 intros n i k J. destruct (root_exact R _ J) as [x [[K [[Y T]|[Y T]]] [X [U L]]]];[discriminate|].
 injection T;intro E. exists x. split;auto. split;[auto|].
 rewrite <-L. exact (@product_budget D P C G W B O x (proj1 Y)).
Qed.
Theorem depict_drawn : exists U, drawn f D U /\ indexed P U.
Proof.
 exists rendered. split; [exists ch;exact (conj realized (conj embedded limited))|].
 exact altered_indexed.
Qed.
End Render.
