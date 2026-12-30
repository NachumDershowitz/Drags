(* Compatible union, represented relative to the common label,
   successor and indegree data on the union of the operands. *)
From Coq Require Import List Arith Lia Permutation.
Require Import Sharing.
Import ListNotations.
Set Implicit Arguments.
Definition deg G x := roots G x + Wiring.pred G x.
Definition part G S := forall x, live G x ->
  live S x /\ label G x=label S x /\ args G x=args S x /\ deg G x=deg S x.
Definition union D E S := part D S /\ part E S /\
  (forall x,live S x <-> live D x \/ live E x).
Definition overlap D E I := part I D /\ part I E /\
  (forall x,live I x <-> live D x /\ live E x).
Lemma self_part D : part D D.
Proof. unfold part;auto. Qed.
Lemma part_chain D E S : part D E -> part E S -> part D S.
Proof.
 intros A B x X. destruct (A x X) as [Y [L [Q R]]].
 destruct (B x Y) as [Z [L' [Q' R']]]. repeat split;auto;congruence.
Qed.
Lemma part_value D S (P:part D S) (d:graph_ok D) x :
 live D x -> bisim D S x x.
Proof.
 intro X. exists (fun u v => live D u /\ u=v);split;auto.
 intros u v [U ->]. destruct (P v U) as [Y [L [Q R]]].
 rewrite <- Q; repeat split;auto. apply all_diagonal.
 intros;split;auto;eapply closed_args;eauto.
Qed.
Lemma part_transfer D E S T (A:part D S) (B:part E T)
 (d:graph_ok D) (e:graph_ok E) x y : bisim D E x y -> bisim S T x y.
Proof.
 intro H. destruct (bisim_step H) as [X [Y _]].
 eapply bisim_trans;[apply bisim_sym; exact (part_value A d x X)|].
 eapply bisim_trans;[exact H|exact (part_value B e y Y)].
Qed.
Lemma join_data D E S : union D E S -> Wiring.union_data D E S.
Proof.
 intros [A [B U]]. constructor;[exact U| |];intros x X.
 - destruct (A _ X) as [_ [J [K _]]]; split;auto.
 - destruct (B _ X) as [_ [J [K _]]]; split;auto.
Qed.
Lemma count_yes G (d:graph_ok G) x : live G x -> count_occ Nat.eq_dec (verts G) x=1.
Proof. apply (proj1 (NoDup_count_occ' Nat.eq_dec _) (once d)). Qed.
Lemma count_no G x : ~ live G x -> count_occ Nat.eq_dec (verts G) x=0.
Proof. apply count_occ_not_In. Qed.
Lemma cover_perm D E S I (d:graph_ok D) (e:graph_ok E) (s:graph_ok S) (i:graph_ok I)
 (U:union D E S) (M:overlap D E I) :
 Permutation (verts S++verts I) (verts D++verts E).
Proof.
 apply (proj2 (Permutation_count_occ Nat.eq_dec _ _));intro x.
 rewrite !count_occ_app.
 destruct U as [_ [_ J]], M as [_ [_ K]].
 specialize (J x);specialize (K x).
 destruct (in_dec Nat.eq_dec x (verts D)) as [A|A],
          (in_dec Nat.eq_dec x (verts E)) as [B|B];
 change (live D x) in A || change (~ live D x) in A;
 change (live E x) in B || change (~ live E x) in B.
 - rewrite (count_yes d x A),(count_yes e x B),(count_yes s x ltac:(tauto)),(count_yes i x ltac:(tauto));auto.
 - rewrite (count_yes d x A),(count_no E x B),(count_yes s x ltac:(tauto)),(count_no I x ltac:(tauto));auto.
 - rewrite (count_no D x A),(count_yes e x B),(count_yes s x ltac:(tauto)),(count_no I x ltac:(tauto));auto.
 - rewrite (count_no D x A),(count_no E x B),(count_no S x ltac:(tauto)),(count_no I x ltac:(tauto));auto.
Qed.

Definition slots (p:nat->bool) G y :=
 Wiring.vsum (args G y) (fun x=>if p x then 1 else 0).
Definition credits (p:nat->bool) G y := if p y then deg G y else 0.
Lemma balance G (g:graph_ok G) p :
 mass G p + Wiring.vsum (verts G) (slots p G) = Wiring.vsum (verts G) (credits p G).
Proof.
 assert (W:Wiring.vsum (verts G) (slots p G)=
   Wiring.vsum (verts G) (fun x=>if p x then Wiring.pred G x else 0)).
 { transitivity (Wiring.vsum (verts G)
      (fun x=>count_occ Nat.eq_dec (filter p (Wiring.heads G)) x)).
   - rewrite Wiring.occurrence_sum.
     + rewrite <- sum_edges. unfold slots,Wiring.heads. change
       (Wiring.vsum (verts G) (fun y=> Wiring.vsum (args G y) (fun x=>if p x then 1 else 0))=
        Wiring.vsum (flat_map (args G) (verts G)) (fun x=>if p x then 1 else 0)).
       generalize (verts G); induction l; simpl; auto. now rewrite vsum_plus,IHl.
     + exact (once g).
     + intros z Z. apply filter_In in Z. destruct Z as [Z _].
       apply in_flat_map in Z. destruct Z as [y [Y A]]. eapply closed_args;eauto.
   - apply Wiring.vsum_ext; intros. rewrite Wiring.filter_occ; reflexivity. }
 rewrite W. unfold mass,weight. rewrite <-vsum_add.
 apply Wiring.vsum_ext; intros x _. unfold credits,deg; destruct (p x);auto.
Qed.
Lemma inclusion_exclusion D E S I (d:graph_ok D) (e:graph_ok E) (s:graph_ok S) (i:graph_ok I)
 (U:union D E S) (M:overlap D E I) p :
 mass S p + mass I p = mass D p + mass E p.
Proof.
 pose proof (cover_perm d e s i U M) as P.
 assert (W:forall f:graph->nat->nat,
    (forall G, part G S -> forall x,live G x -> f G x=f S x) ->
     Wiring.vsum (verts S) (f S)+Wiring.vsum (verts I) (f I)=
     Wiring.vsum (verts D) (f D)+Wiring.vsum (verts E) (f E)).
 { intros f H.
   pose proof (vsum_perm (f S) P) as L. rewrite !vsum_plus in L.
   rewrite (Wiring.vsum_ext _ _ _ (H I (part_chain (proj1 M) (proj1 U)))),
     (Wiring.vsum_ext _ _ _ (H D (proj1 U))),
     (Wiring.vsum_ext _ _ _ (H E (proj1 (proj2 U))));auto. }
 pose proof (W (credits p) ltac:(intros G B x X;unfold credits;rewrite (proj2 (proj2 (proj2 (B x X))));auto)) as C.
 pose proof (W (slots p) ltac:(intros G B x X;unfold slots;rewrite (proj1 (proj2 (proj2 (B x X))));auto)) as F.
 pose proof (balance d p). pose proof (balance e p). pose proof (balance s p).
 pose proof (balance i p). lia.
Qed.
Lemma from_side D E S T (d:graph_ok D) (e:graph_ok E)
 (A:part D S) (B:part E T) (W:sharing D E) x :
 live D x -> exists y,bisim S T x y.
Proof.
 intro U. destruct (proj1 (proj1 W) x U) as [y Y].
 exists y; exact (part_transfer A B d e Y).
Qed.
Lemma sums_cover D E D' E' S T (d:graph_ok D) (e:graph_ok E)
 (d':graph_ok D') (e':graph_ok E') (A:union D E S) (B:union D' E' T)
 (X:sharing D D') (Y:sharing E E') :
 forall x,live S x -> exists y,bisim S T x y.
Proof.
 destruct A as [A [J F]], B as [B [K H]]. intros x L. apply F in L.
 destruct L as [U|V];[exact (from_side d d' A B X x U)|exact (from_side e e' J K Y x V)].
Qed.
Lemma part_mass D E S T (d:graph_ok D) (e:graph_ok E)
 (A:part D S) (B:part E T) (W:sharing D E) p q (F:agree S T p q) :
 mass D p=mass E q.
Proof. apply (proj2 W); intros x y L. apply F. exact (part_transfer A B d e L). Qed.
Theorem theorem61_sum D E D' E' S T I J
 (d:graph_ok D) (e:graph_ok E) (d':graph_ok D') (e':graph_ok E')
 (s:graph_ok S) (t:graph_ok T) (i:graph_ok I) (j:graph_ok J)
 (A:union D E S) (B:union D' E' T) (K:overlap D E I) (L:overlap D' E' J)
 (X:sharing D D') (Y:sharing E E') (Z:sharing I J) :
 sharing S T.
Proof.
 split.
 - split;[exact (sums_cover d e d' e' A B X Y)|].
   intros x U. destruct (sums_cover d' e' d e B A (sharing_sym X) (sharing_sym Y) x U)
      as [y V];exists y;apply bisim_sym;auto.
 - intros p q F. pose proof (inclusion_exclusion d e s i A K p).
   pose proof (inclusion_exclusion d' e' t j B L q).
   pose proof (part_mass d d' (proj1 A) (proj1 B) X F).
   pose proof (part_mass e e' (proj1 (proj2 A)) (proj1 (proj2 B)) Y F).
   pose proof (part_mass i j (part_chain (proj1 K) (proj1 A))
         (part_chain (proj1 L) (proj1 B)) Z F). lia.
Qed.

Theorem theorem61_product ar D E D' E' S T I J W V
 (d:graph_ok D) (e:graph_ok E) (d':graph_ok D') (e':graph_ok E')
 (s:Wiring.Good ar S) (t:Wiring.Good ar T) (i:graph_ok I) (j:graph_ok J)
 (A:union D E S) (B:union D' E' T) (K:overlap D E I) (L:overlap D' E' J)
 (X:sharing D D') (Y:sharing E E') (Z:sharing I J)
 (w:Wiring.valid S W) (v:Wiring.valid T V) (c:coherent S W) (c':coherent T V)
 (m:same_labels S T W V) (a:pointed S T W V \/ matches S T W V)
 (b:same_charges S T W V) : sharing (output S W) (output T V).
Proof.
 apply (Lemma49_sharing s t w v c c' m);auto.
 exact (theorem61_sum d e d' e' (wf_from_signature s) (wf_from_signature t) i j A B K L X Y Z).
Qed.

Definition empty := Graph [] (fun _=>inr 0) (fun _=>[]) (fun _=>0).
Lemma empty_ok : graph_ok empty.
Proof. constructor; [constructor|intros x y H;contradiction|intros; reflexivity]. Qed.
Lemma empty_part G : part empty G.
Proof. intros x X;contradiction. Qed.
Lemma triv_overlap D E (H:forall x,live D x -> ~live E x) : overlap D E empty.
Proof.
 split;[apply empty_part|]. split;[apply empty_part|].
 intro x. split;[contradiction|intros [P Q];exfalso;exact (H x P Q)].
Qed.
Theorem lemma33 D E D' E' S T
 (d:graph_ok D) (e:graph_ok E) (d':graph_ok D') (e':graph_ok E')
 (s:graph_ok S) (t:graph_ok T) (A:union D E S) (B:union D' E' T)
 (X:sharing D D') (Y:sharing E E')
 (K:forall x,live D x -> ~live E x) (L:forall x,live D' x -> ~live E' x) :
 (forall x,live D x -> deg D x=deg S x) /\
 (forall x,live E x -> deg E x=deg S x) /\ sharing S T.
Proof.
 split; [intros;exact (proj2 (proj2 (proj2 (proj1 A _ H))))|].
 split; [intros;exact (proj2 (proj2 (proj2 (proj1 (proj2 A) _ H))))|].
 exact (theorem61_sum d e d' e' s t empty_ok empty_ok A B
   (triv_overlap D E K) (triv_overlap D' E' L) X Y (sharing_refl empty_ok)).
Qed.

Lemma pred_sum G x : Wiring.pred G x =
 Wiring.vsum (verts G) (fun y=>count_occ Nat.eq_dec (args G y) x).
Proof.
 unfold Wiring.pred, Wiring.heads, verts, args.
 generalize (Wiring.names G); induction l;simpl;auto. now rewrite count_occ_app,IHl.
Qed.
Lemma vsum_sub l r f : NoDup l -> incl l r -> Wiring.vsum l f <= Wiring.vsum r f.
Proof.
 intro T. revert r. induction T as [|a l N D IH];intros r K; simpl; [lia|].
 destruct (in_split a r (K a (or_introl eq_refl))) as [p [q E]];subst r.
 assert (L:incl l (p++q)).
 { intros y Y. specialize (K y (or_intror Y)).
   rewrite in_app_iff in *. simpl in K. destruct K as [T|[<-|T]];auto;contradiction. }
 specialize (IH _ L). rewrite vsum_plus in IH|-*. simpl;lia.
Qed.
Lemma pred_mono A S (a:graph_ok A) (P:forall x,live A x ->
 live S x /\ args A x=args S x) y : Wiring.pred A y<=Wiring.pred S y.
Proof.
 rewrite !pred_sum. transitivity (Wiring.vsum (verts A)
    (fun x=>count_occ Nat.eq_dec (args S x) y)).
 - apply Nat.eq_le_incl. apply Wiring.vsum_ext. intros x X.
   now rewrite (proj2 (P x X)).
 - apply vsum_sub;[apply once;auto|intros x X;exact (proj1 (P x X))].
Qed.
Definition fixed (G:graph) (k:nat->bool) :=
 forall x y, live G x -> k x=true -> In y (args G x) -> k y=true.
Definition region G k :=
 let l:=filter k (verts G) in
 Graph l (label G) (args G) (fun x=>deg G x-count_occ Nat.eq_dec (flat_map (args G) l) x).
Lemma selected G k x : live (region G k) x <-> live G x /\ k x=true.
Proof. apply filter_In. Qed.
Lemma region_good ar G k (s:Wiring.Good ar G) (D:fixed G k) : Wiring.Good ar (region G k).
Proof.
 constructor.
 - apply NoDup_filter. exact (Wiring.unique s).
 - intros x X. apply selected in X. exact (Wiring.shape s x (proj1 X)).
 - intros x y X Y. apply selected in X. apply selected. split.
   + eapply Wiring.closed;[exact s|exact (proj1 X)|exact Y].
   + exact (D x y (proj1 X) (proj2 X) Y).
Qed.
Lemma region_part ar G k (s:Wiring.Good ar G) (D:fixed G k) : part (region G k) G.
Proof.
 intros x X. split;[apply selected in X;tauto|]. split;[reflexivity|]. split;[reflexivity|].
 pose proof (pred_mono G (wf_from_signature (region_good s D))
   ltac:(intros z Z;apply selected in Z;split;[tauto|reflexivity]) x) as H.
 change (deg G x - Wiring.pred (region G k) x + Wiring.pred (region G k) x = deg G x).
 unfold deg;lia.
Qed.

Definition same_data A B := (forall x,live A x <-> live B x) /\
 forall x,live A x -> label A x=label B x /\ args A x=args B x /\ roots A x=roots B x.
Lemma on_common A B G (a:graph_ok A) (b:graph_ok B) (p:part A G) (q:part B G)
 (H:forall x,live A x <-> live B x) : same_data A B.
Proof.
 assert (D:forall x, live A x -> live B x /\ args A x=args B x).
 { intros x X. split; [apply H;auto|].
   destruct (p _ X) as [_ [_ [P _]]]. destruct (q _ (proj1 (H _) X)) as [_ [_ [Q _]]];congruence. }
 split;auto. intros x X. destruct (p _ X) as [_ [L [P K]]].
 destruct (q _ (proj1 (H _) X)) as [_ [M [Q Z]]]. split;[congruence|]. split;[congruence|].
 pose proof (pred_mono B a D x). pose proof (pred_mono A b
   ltac:(intros z T;apply H in T;destruct (D z T);auto) x).
 unfold deg in *; lia.
Qed.
Lemma part_inside A B G (P:part A G) (Q:part B G)
 (K:forall x,live A x -> live B x) : part A B.
Proof.
 intros x X. destruct (P x X) as [_ [U [V W]]].
 destruct (Q x (K x X)) as [_ [I [J Y]]]. repeat split;auto;congruence.
Qed.
Definition has G x := if in_dec Nat.eq_dec x (verts G) then true else false.
Lemma has_iff G x : has G x=true <-> live G x.
Proof. unfold has,live;destruct (in_dec _ _ _);intuition discriminate. Qed.
Lemma fixed_part D G (d:graph_ok D) (A:part D G) : fixed G (has D).
Proof.
 intros x y _ L Y. apply has_iff in L. apply has_iff.
 eapply closed_args;[exact d|exact L|]. now rewrite (proj1 (proj2 (proj2 (A x L)))).
Qed.
Lemma fixed_union G f g (F:fixed G f) (J:fixed G g) :
 fixed G (fun x=>orb (f x) (g x)).
Proof. intros x y X H U;rewrite Bool.orb_true_iff in *;firstorder. Qed.
Theorem sums_exist ar D E G (g:Wiring.Good ar G) (d:graph_ok D) (e:graph_ok E)
 (A:part D G) (B:part E G) :
 exists S, Wiring.Good ar S /\ part S G /\ union D E S.
Proof.
 set (f:=fun x=>orb (has D x) (has E x)).
 pose proof (fixed_union (fixed_part d A) (fixed_part e B)) as F.
 assert (H:forall x,live (region G f) x <-> live D x \/ live E x).
 { intro x. rewrite selected. unfold f. rewrite Bool.orb_true_iff,!has_iff.
   split;[tauto|]. intros [X|X];split; firstorder. }
 exists (region G f). split;[exact (region_good g F)|].
 pose proof (region_part g F) as T. split;[exact T|]. split.
 - eapply part_inside;[exact A|exact T|]. intros;apply H;auto.
 - split; [|exact H]. eapply part_inside;[exact B|exact T|]. intros;apply H;auto.
Qed.
Inductive evaluation : list graph -> graph -> Prop :=
| atom D : evaluation [D] D
| plus a b A B S : evaluation a A -> evaluation b B -> union A B S -> evaluation (a++b) S.
Lemma leaf_spec l S : evaluation l S -> (forall D,In D l -> part D S) /\
 (forall x,live S x <-> exists D,In D l /\ live D x).
Proof.
 induction 1.
 - split;[intros X [<-|[]];apply self_part|]. intros x.
   split;[intros L;exists D;simpl;auto|intros [A [[<-|[]] H]];auto].
 - destruct IHevaluation1 as [M J],IHevaluation2 as [N K],H1 as [U [V W]].
   split.
   + intros D X. apply in_app_iff in X. destruct X;eauto using part_chain.
   + intro x. rewrite W,J,K. split.
     * intros [[D [A1 A2]]|[D [B1 B2]]];exists D;rewrite in_app_iff;auto.
     * intros [D [X Y]]. apply in_app_iff in X. destruct X; eauto.
Qed.
Lemma eval_part l S G (H:evaluation l S) (F:forall D,In D l -> part D G) : part S G.
Proof.
 destruct (leaf_spec H) as [K U]. intros x X. apply U in X.
 destruct X as [D [L W]]. destruct (K _ L _ W) as [_ [A [B C]]].
 destruct (F _ L _ W) as [P [E [M N]]]. repeat split;auto;congruence.
Qed.
Theorem lemma62_assoc l G S T (s:graph_ok S) (t:graph_ok T)
 (H:evaluation l S) (K:evaluation l T) (F:forall D,In D l -> part D G) :
 same_data S T.
Proof.
 apply (on_common s t (eval_part H F) (eval_part K F)).
 intro x. now rewrite (proj2 (leaf_spec H)),(proj2 (leaf_spec K)).
Qed.
Theorem lemma62_laws D E S : (union D E S -> union E D S) /\
 union D D D /\ union D empty D /\ union empty D D.
Proof.
 unfold union. pose proof (self_part D). pose proof (empty_part D).
 assert (F:forall x,~live empty x) by (intros x X;contradiction).
 firstorder.
Qed.
