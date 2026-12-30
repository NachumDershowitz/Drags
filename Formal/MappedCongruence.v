(* Congruence with explicit whole-fibre maps. The product clause uses
   common context coordinates; its map is the restriction of the given
   map on the pattern and identity on the context. *)
From Coq Require Import List Arith.
Require Import Sharing Indexed ChurchRosser RootMaps ExplicitMaps NamedSum NamedWeakening.
Set Implicit Arguments.

Definition restrict_map D C P (eta mu:nat->nat) :=
 forall x,rooted P x -> (rooted D x /\ mu x=eta x) \/ (live C x /\ mu x=x).
Inductive mapped_generated (eqns:Rel named) : named -> named -> (nat->nat) -> Prop :=
| m_equation D E f : eqns D E -> root_map D E f -> mapped_generated eqns D E f
| m_sharing D E f : root_map D E f -> mapped_sharing D E f -> mapped_generated eqns D E f
| m_iso D E f : root_map D E f -> equimorphism D E f -> mapped_generated eqns D E f
| m_identity D : mapped_generated eqns D D (fun x=>x)
| m_inverse D E f : mapped_generated eqns D E f ->
     mapped_generated eqns E D (inverse D f)
| m_compose D E K f g : mapped_generated eqns D E f -> mapped_generated eqns E K g ->
     mapped_generated eqns D K (fun x=>g (f x))
| m_product D E P Q C G H W V eta mu :
     mapped_generated eqns D E eta -> extension D E P Q C G H W V eta ->
     root_map P Q mu -> restrict_map D C P eta mu -> mapped_generated eqns P Q mu
| m_support D E f g : mapped_generated eqns D E f ->
     (forall x,rooted D x -> g x=f x) -> mapped_generated eqns D E g.

Lemma generated_forget eqns D E f (G:mapped_generated eqns D E f) :
 generated eqns D E /\ root_map D E f.
Proof.
 induction G.
 - split;auto. apply gen;auto.
 - split;auto. apply repr. exact (proj2 (mapped_iff H) H0).
 - split;auto. apply rename. exists f;split;auto. intros x X;apply H;auto.
 - split;[apply refl|apply root_identity].
 - destruct IHG as [A B]. split;[apply sym;auto|exact (root_inverse B)].
 - destruct IHG1 as [A B],IHG2 as [C Z].
   split;[eapply trans;eauto|exact (root_compose B Z)].
 - split;[|assumption]. eapply context;[exact (proj1 IHG)|].
   exists C,G,H,W,V,eta;assumption.
 - split;[apply IHG|]. exact (root_ext g (proj2 IHG) H).
Qed.
Lemma generated_map eqns D E f : mapped_generated eqns D E f -> root_map D E f.
Proof. intro G;exact (proj2 (generated_forget G)). Qed.
Lemma replace_map eqns D E f g (G:mapped_generated eqns D E f) (B:root_map D E g) :
 mapped_generated eqns D E g.
Proof.
 eapply m_support;[exact G|]. intros x X;exact (root_unique B (generated_map G) X).
Qed.

Lemma extension_eta D E P Q C G H W V eta (A:extension D E P Q C G H W V eta) :
 root_map D E eta.
Proof. apply root_from;[exact (paired A)|exact (eta_mate A)]. Qed.
Lemma extension_restrict D E P Q C G H W V eta mu
 (A:extension D E P Q C G H W V eta) (B:root_map P Q mu) :
 restrict_map D C P eta mu.
Proof.
 intros x X. destruct (inherited A (root_at B X)) as [M|[N T]].
 - left. split;[apply M|exact (mate_unique M (eta_mate A (proj1 M)))].
 - right;auto.
Qed.
Lemma mapped_product eqns D E P Q C G H W V eta f mu
 (B:mapped_generated eqns D E f) (A:extension D E P Q C G H W V eta)
 (R:root_map P Q mu) : mapped_generated eqns P Q mu.
Proof.
 eapply m_product;[exact (replace_map B (extension_eta A))|exact A|exact R|].
 exact (extension_restrict A R).
Qed.

Definition aligned_equations (eqns:Rel named) := forall D E,eqns D E -> aligned D E.
Theorem generated_exists eqns (L:aligned_equations eqns) D E (G:generated eqns D E) :
 exists f,mapped_generated eqns D E f.
Proof.
 induction G as [D E A|D E S|D E [f [R N]]|D|D E G [f F]|D E K G [f F] H [g B]|
                 D E P Q G [f F] [C [J [J' [W [V [eta A]]]]]]].
 - exists (transport D E). apply m_equation;auto. apply fibre_bijection,L;auto.
 - exists (transport D E). pose proof (proj1 (fibre_bijection D E) (proj1 (proj2 S))) as M.
   apply m_sharing;auto. apply (proj1 (mapped_iff M));auto.
 - exists f. apply m_iso;auto. apply root_iso;auto.
 - exists (fun x=>x). apply m_identity.
 - exists (inverse D f);exact (m_inverse F).
 - exists (fun x=>g (f x));exact (m_compose F B).
 - exists (transport P Q).
   exact (mapped_product F A (proj1 (fibre_bijection P Q) (residual A))).
Qed.
Theorem generated_iff eqns (L:aligned_equations eqns) D E f :
 mapped_generated eqns D E f <-> generated eqns D E /\ root_map D E f.
Proof.
 split;[apply generated_forget|].
 intros [G B]. destruct (generated_exists L G) as [g H]. exact (replace_map H B).
Qed.

(* The disjoint-sum law follows from the empty product. Names chosen
   for the common summand agree in both literal sums. *)
Definition sum_map D (eta:nat->nat) x :=
 if in_dec Nat.eq_dec x (support D) then eta x else x.
Lemma mapped_index eqns D E (I:indexed D E) :
 mapped_generated eqns D E (transport D E).
Proof.
 pose proof (proj1 (fibre_bijection D E) (proj1 (proj2 I))) as B.
 apply m_sharing;[exact B|apply (proj1 (mapped_iff B));auto].
Qed.
Theorem mapped_sum eqns D E K P Q eta
 (H:mapped_generated eqns D E eta) (A:literal D K P) (B:literal E K Q) :
 mapped_generated eqns P Q (sum_map D eta).
Proof.
 pose proof (generated_map H) as Z.
 pose proof (empty_ext A B (root_alignment Z)) as J.
 pose proof (mapped_product H J (proj1 (fibre_bijection _ _) (residual J))) as L.
 pose proof (m_compose (m_compose (mapped_index eqns (rename_index (nilrename P))) L)
   (m_inverse (mapped_index eqns (rename_index (nilrename Q))))) as G.
 eapply replace_map;[exact G|]. apply root_from;[exact (root_alignment (generated_map G))|].
 intros x X. unfold sum_map. destruct (in_dec Nat.eq_dec x (support D)) as [R|N].
 - apply support_ok in R. pose proof (root_at Z R) as M.
   exact (mate_cat (mate_cat (mate_rev (into_root A R)) M) (into_root B (proj1 (proj2 M)))).
 - destruct (from_root A X) as [M|M].
   + exfalso;apply N,support_ok;exact (proj1 M).
   + exact (mate_cat (mate_rev M) (into_root (literal_flip B) (proj1 M))).
Qed.
