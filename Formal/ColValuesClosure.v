(* The second, value-level closure of a finite diagram. This file only
   uses the provisional graph and a finite list of required equations.
   Close under symmetry, transitivity and descent through argument slots.
   No enumeration of equivalence relations is needed. *)
From Coq Require Import List Bool Arith Lia.
Require Import Sharing Category.
Import ListNotations.
Set Implicit Arguments.

Definition table := list (nat*nat).
Definition related (R:table) x y := In (x,y) R.
Definition mem (R:table) x y := if in_dec pair_eq (x,y) R then true else false.
Lemma mem_spec R x y : mem R x y=true <-> related R x y.
Proof. unfold mem,related;destruct in_dec;intuition discriminate. Qed.
Definition on_vertices (Q:graph) (R:table) :=
 forall x y,related R x y -> live Q x /\ live Q y.

(* A pass adds consequences of the previous table. *)
Definition via (Q:graph) (R:table) (p:nat*nat) :=
  map (fun z=>(fst p,z)) (filter (mem R (snd p)) (verts Q)).
Definition slots (Q:graph) (p:nat*nat) :=
  combine (args Q (fst p)) (args Q (snd p)).
Definition grow Q (R:table) : table :=
  nodup pair_eq (R ++ map (fun p=>(snd p,fst p)) R ++
                 flat_map (via Q R) R ++ flat_map (slots Q) R).

Lemma grows Q R x y :
 related (grow Q R) x y <->
 related R x y \/ related R y x \/
 (exists z,related R x z /\ related R z y /\ live Q y) \/
 (exists u v,related R u v /\ In (x,y) (combine (args Q u) (args Q v))).
Proof.
 unfold related,grow. rewrite nodup_In,!in_app_iff,in_map_iff,!in_flat_map.
 split.
 - intros [P|[[[u v] [K U]]|[[[u v] [T J]]|[[u v] [T J]]]]];auto.
   + inversion K;subst;auto.
   + unfold via in J. apply in_map_iff in J as [z [K W]]. inversion K;subst.
     apply filter_In in W as [A B];apply mem_spec in B.
     right;right;left;exists v;auto.
   + right;right;right. exists u,v;auto.
 - intros [P|[P|[[z [H [U Y]]]|[u [v [H J]]]]]];auto.
   + right;left;exists (y,x);auto.
   + right;right;left. exists (x,z);split;auto. apply in_map_iff.
     exists y;split;auto. apply filter_In;split;auto;apply mem_spec;exact U.
   + right;right;right. exists (u,v);auto.
Qed.
Lemma grow_sub Q R : incl R (grow Q R).
Proof. intros [x y] E. apply grows;auto. Qed.
Lemma grow_live Q R (g:graph_ok Q) (L:on_vertices Q R) : on_vertices Q (grow Q R).
Proof.
 intros x y P;apply grows in P. destruct P as [P|[P|[[z [F [K Y]]]|[u [v [F K]]]]]].
 - exact (L _ _ P).
 - destruct (L _ _ P);auto.
 - destruct (L _ _ F);auto.
 - destruct (L _ _ F) as [U V].
   split;[eapply closed_args;[exact g|exact U|eapply in_combine_l;exact K]|
          eapply closed_args;[exact g|exact V|eapply in_combine_r;exact K]].
Qed.
Lemma relation_bound Q R (L:on_vertices Q R) (N:NoDup R) :
 length R<=length (verts Q)*length (verts Q).
Proof.
 rewrite <-length_prod. apply NoDup_incl_length;[exact N|].
 intros [x y] T. apply in_prod_iff;apply L;exact T.
Qed.

(* The length comparison is an early stopping test. A strict increase
   consumes at least one of the remaining ordered vertex pairs. *)
Fixpoint saturate (Q:graph) (fuel:nat) (R:table) : table :=
 match fuel with
 | 0=>R
 | S k=>let S':=grow Q R in
         if Nat.leb (length S') (length R) then R else saturate Q k S'
 end.
Definition fixed Q R := incl (grow Q R) R.
Lemma saturated Q k R (g:graph_ok Q) (L:on_vertices Q R) (N:NoDup R)
 (M:length (verts Q)*length (verts Q)<=length R+k) :
 fixed Q (saturate Q k R).
Proof.
 revert R L N M. induction k as [|k IH];intros R L N M;cbn [saturate].
 - apply NoDup_length_incl;[exact N| |apply grow_sub].
   pose proof (relation_bound (grow_live g L) (NoDup_nodup _ _));lia.
 - destruct (Nat.leb (length (grow Q R)) (length R)) eqn:E.
   + apply Nat.leb_le in E. apply NoDup_length_incl;auto;apply grow_sub.
   + apply Nat.leb_gt in E. apply IH;[apply grow_live;auto|apply NoDup_nodup|lia].
Qed.
Lemma saturation_live Q k R (g:graph_ok Q) (L:on_vertices Q R) :
 on_vertices Q (saturate Q k R).
Proof.
 revert R L;induction k;intros R L;cbn [saturate];auto.
 destruct Nat.leb;auto;apply IHk,grow_live;auto.
Qed.
Lemma saturation_sub Q k R : incl R (saturate Q k R).
Proof.
 revert R;induction k;intro R;cbn [saturate];[apply incl_refl|].
 destruct Nat.leb;[apply incl_refl|eapply incl_tran;[apply grow_sub|apply IHk]].
Qed.


Definition diagonal Q : table := map (fun x=>(x,x)) (verts Q).
Definition seed Q (E:table) := nodup pair_eq (diagonal Q ++ E).
Definition closed_pairs Q E :=
 saturate Q (length (verts Q)*length (verts Q)) (seed Q E).

Lemma in_seed Q E x y :
 related (seed Q E) x y <-> (live Q x /\ x=y) \/ related E x y.
Proof.
 unfold related,seed,diagonal;rewrite nodup_In,in_app_iff,in_map_iff.
 split;[intros [[z [Z X]]|T];[inversion Z;subst;auto|auto]|].
 intros [[X ->]|T];[left;eauto|auto].
Qed.
Lemma seed_live Q E (U:on_vertices Q E) : on_vertices Q (seed Q E).
Proof. intros x y H;apply in_seed in H;destruct H as [[X ->]|T];auto. Qed.

Record closure (Q:graph) (E R:table) : Prop := {
 valid_pairs : on_vertices Q R;
 diagonal_in : forall x, live Q x -> related R x x;
 equations_in : incl E R;
 symmetric : forall x y, related R x y -> related R y x;
 transitive : forall x y z, related R x y -> related R y z -> related R x z;
 descend : forall u v, related R u v -> forall x y,
   In (x,y) (combine (args Q u) (args Q v)) -> related R x y
}.

Theorem finite_closure Q E (g:graph_ok Q) (U:on_vertices Q E) :
 closure Q E (closed_pairs Q E).
Proof.
 assert (A:on_vertices Q (closed_pairs Q E)) by (apply saturation_live;auto;apply seed_live;auto).
 assert (B:fixed Q (closed_pairs Q E)).
 { apply saturated;[exact g|apply seed_live;exact U|apply NoDup_nodup|lia]. }
 constructor;[exact A| | | | |].
 - intros x X. apply saturation_sub,in_seed;auto.
 - intros [x y] T. apply saturation_sub,in_seed;auto.
 - intros x y S;apply B,grows;auto.
 - intros x y z S T;apply B,grows;right;right;left;exists y.
   exact (conj S (conj T (proj2 (A y z T)))).
 - intros u v S x y T;apply B,grows;right;right;right. exists u,v;auto.
Qed.

(* Soundness for any relation satisfying the generating clauses. *)
Section Soundness.
Variables Q:graph.
Variable P:relation.
Hypothesis rp:forall x,live Q x->P x x.
Hypothesis sp:forall x y,P x y->P y x.
Hypothesis tp:forall x y z,P x y->P y z->P x z.
Hypothesis dp:forall u v,live Q u->live Q v->P u v->forall x y,
 In (x,y) (combine (args Q u) (args Q v))->P x y.
Definition models R := forall x y,related R x y -> P x y.
Lemma one_pass R (V:on_vertices Q R) (M:models R) : models (grow Q R).
Proof.
 intros x y H;apply grows in H.
 destruct H as [H|[H|[[z [A [B _]]]|[u [v [A B]]]]]].
 - apply M;auto.
 - apply sp,M;auto.
 - exact (@tp _ _ _ (M _ _ A) (M _ _ B)).
 - destruct (V _ _ A) as [U W]. exact (@dp u v U W (M _ _ A) x y B).
Qed.
Lemma all_passes (g:graph_ok Q) k R (V:on_vertices Q R) (M:models R) :
 models (saturate Q k R).
Proof.
 revert R V M. induction k;intros R V M;cbn [saturate];auto.
 destruct Nat.leb;auto. apply IHk;[apply grow_live;auto|apply one_pass;auto].
Qed.
Theorem least_closure E (g:graph_ok Q) (V:on_vertices Q E) (M:models E) :
 models (closed_pairs Q E).
Proof.
 apply all_passes;[exact g|apply seed_live;exact V|].
 intros x y T. apply in_seed in T;destruct T as [[X ->]|H];auto.
Qed.
End Soundness.

Lemma internal_parent Q (g:graph_ok Q) x y (X:live Q x) (Y:In y (args Q x)) :
 internal Q x.
Proof.
 split;auto. destruct (label Q x) as [a|a] eqn:D;eauto.
 rewrite (leaf g x X D) in Y;contradiction.
Qed.
Lemma descend_map (P:relation) (f:nat->nat) us vs x y
 (T:Forall2 P (map f us) (map f vs)) (E:In (x,y) (combine us vs)) : P (f x) (f y).
Proof.
 revert vs T E. induction us as [|u us IH];intros [|v vs] T E;try contradiction.
 inversion T;subst. destruct E as [J|J];[inversion J;subst;auto|eauto].
Qed.
Theorem forced_pairs Q H E m (g:graph_ok Q) (h:graph_ok H) (V:on_vertices Q E)
 (M:arrow Q H m) (A:forall x y,related E x y->bisim H H (cv m x) (cv m y)) :
 forall x y,related (closed_pairs Q E) x y->bisim H H (cv m x) (cv m y).
Proof.
 apply (@least_closure Q (fun x y=>bisim H H (cv m x) (cv m y)));
    [| | | |exact g|exact V|exact A].
 - intros x X. apply bisim_refl;[exact h|exact (v_live M x X)].
 - intros;apply bisim_sym;auto.
 - intros x y z C D. exact (bisim_trans C D).
 - intros u v U T F x y K.
   pose proof (internal_parent g u x U (in_combine_l _ _ _ _ K)) as L.
   pose proof (internal_parent g v y T (in_combine_r _ _ _ _ K)) as R.
   destruct (bisim_step F) as [_ [_ [_ Z]]].
   rewrite (proj2 (v_internal M L)),(proj2 (v_internal M R)) in Z.
   exact (@descend_map _ _ _ _ _ _ Z K).
Qed.


(* Select the first internal representative, falling back to the first
   sprout only for a class without an internal vertex. *)
Definition is_op (Q:graph) x := match label Q x with inl _=>true | _=>false end.
Definition candidates Q := filter (is_op Q) (verts Q) ++ verts Q.
Definition choose Q R x := hd 0 (filter (mem R x) (candidates Q)).
Lemma hd_in (l:list nat) x (H:In x l) : In (hd 0 l) l.
Proof. destruct l;[contradiction|now left]. Qed.
Lemma front_hd (l k:list nat) x (H:In x l) : In (hd 0 (l++k)) l.
Proof. destruct l;[contradiction|now left]. Qed.

Section Classes.
Context {Q:graph} {E R:table}.
Hypothesis C:closure Q E R.

Lemma choose_related x (X:live Q x) : related R x (choose Q R x).
Proof.
 assert (I:In x (filter (mem R x) (candidates Q))).
 { apply filter_In. split;[apply in_app_iff;auto|apply mem_spec;exact (diagonal_in C x X)]. }
 pose proof (hd_in _ _ I) as H. apply filter_In in H.
 apply mem_spec;exact (proj2 H).
Qed.
Lemma choose_internal x (X:internal Q x) : internal Q (choose Q R x).
Proof.
 destruct X as [V [a A]].
 assert (I:In x (filter (mem R x) (filter (is_op Q) (verts Q)))).
 { apply filter_In;split;[apply filter_In;split;[exact V|unfold is_op;now rewrite A]|
    apply mem_spec;exact (diagonal_in C x V)]. }
 pose proof (front_hd _ (filter (mem R x) (verts Q)) x I) as F.
 rewrite <-filter_app in F. apply filter_In in F as [T _]. apply filter_In in T as [T P].
 split;[exact T|]. change (is_op Q (choose Q R x)=true) in P.
 unfold is_op in P;destruct (label Q (choose Q R x));[eauto|discriminate].
Qed.
Lemma choose_constant x y (T:related R x y) : choose Q R x=choose Q R y.
Proof.
 assert (M:forall z,mem R x z=mem R y z).
 { intro z. destruct (mem R x z) eqn:A,(mem R y z) eqn:B;auto.
   - apply mem_spec in A.
     apply (transitive C y x z (symmetric C x y T)) in A. apply mem_spec in A. congruence.
   - apply mem_spec in B.
     apply (transitive C x y z T) in B. apply mem_spec in B. congruence. }
 unfold choose;rewrite (filter_ext _ _ M);reflexivity.
Qed.
Lemma choose_reflects x y (X:live Q x) (Y:live Q y) :
 choose Q R x=choose Q R y <-> related R x y.
Proof.
 split;[|apply choose_constant]. intro H.
 pose proof (choose_related x X) as T;rewrite H in T.
 exact (transitive C x _ y T (symmetric C y _ (choose_related y Y))).
Qed.
Lemma choose_class x (X:live Q x) : live Q (choose Q R x) /\ choose Q R (choose Q R x)=choose Q R x.
Proof.
 pose proof (choose_related x X) as T.
 split;[exact (proj2 (valid_pairs C _ _ T))|symmetry;apply choose_constant;exact T].
Qed.
Lemma choose_arguments u v (T:related R u v) (N:length (args Q u)=length (args Q v)) :
 map (choose Q R) (args Q u)=map (choose Q R) (args Q v).
Proof.
 pose proof (descend C _ _ T) as F.
 revert F N. generalize (args Q v) as vs. generalize (args Q u) as us.
 induction us as [|x us IH];intros [|y vs] F N;try discriminate;auto.
 cbn. f_equal;[apply choose_constant;apply F;now left|].
 apply IH;[intros a b K;apply F;now right|now inversion N].
Qed.
End Classes.


(* A clash can only occur at two distinct operation symbols. *)
Definition compatible Q (p:nat*nat) :=
 match label Q (fst p), label Q (snd p) with
 | inl a,inl b =>Nat.eqb a b
 | _,_=>true
 end.
Definition consistent Q (R:table) := forallb (compatible Q) R.

Lemma consistent_internal Q R (N:consistent Q R=true) x y
 (X:internal Q x) (Y:internal Q y) (T:related R x y) :
 label Q x=label Q y.
Proof.
 destruct X as [_ [a A]],Y as [_ [b B]].
 pose proof (proj1 (forallb_forall _ _) N (x,y) T) as F.
 cbn [compatible] in F. unfold compatible in F. cbn [fst snd] in F.
 rewrite A,B in F;apply Nat.eqb_eq in F;congruence.
Qed.
Lemma consistency_required Q H E m (g:graph_ok Q) (h:graph_ok H) (V:on_vertices Q E)
 (M:arrow Q H m) (A:forall x y,related E x y->bisim H H (cv m x) (cv m y)) :
 consistent Q (closed_pairs Q E)=true.
Proof.
 apply forallb_forall. intros [x y] T.
 destruct (valid_pairs (finite_closure g V) _ _ T) as [X Y].
 destruct (bisim_step (forced_pairs g h V M A x y T)) as [_ [_ [D _]]].
 unfold compatible;cbn [fst snd].
 destruct (label Q x) as [a|a] eqn:L,(label Q y) as [b|b] eqn:K;auto.
 pose proof (proj1 (v_internal M (conj X (ex_intro _ a L)))) as U.
 pose proof (proj1 (v_internal M (conj Y (ex_intro _ b K)))) as W.
 apply Nat.eqb_eq;congruence.
Qed.

Lemma internal_choice ar Q E R (O:object ar Q) (C:closure Q E R) (F:consistent Q R=true)
 x (X:internal Q x) :
 label Q (choose Q R x)=label Q x /\
 map (choose Q R) (args Q (choose Q R x))=map (choose Q R) (args Q x).
Proof.
 pose proof (choose_internal C X) as Y.
 pose proof (symmetric C _ _ (choose_related C x (proj1 X))) as T.
 pose proof (@consistent_internal Q R F _ _ Y X T) as D. split;[exact D|].
 apply (choose_arguments C _ _ T).
 destruct X as [U [a A]]. destruct Y as [V _].
 exact (eq_trans (proj1 (proj2 O) _ _ V (eq_trans D A))
                 (eq_sym (proj1 (proj2 O) _ _ U A))).
Qed.

