(* Finite descriptions of the bounded comparisons of Definition 88.
   We enumerate root group sizes, the deletion mask, the sequence of
   surviving positions and the ordered list of copies. Repeated copies
   are retained. Copy names and fresh parameter labels are immaterial.
   The enumeration can include non-tests. It does not decide whether
   the two resulting sums are convertible. *)
From Coq Require Import List Arith Lia Bool.
Require Import Sharing ChurchRosser Indexed RootMaps Interface Frames Tests
 CutPlan Comparisons SmallTests.
Require BoundNames.
Import ListNotations.
Set Implicit Arguments.

Local Definition pairs {A B:Type} (xs:list A) (ys:list B) :=
 flat_map (fun x=>map (fun y=>(x,y)) ys) xs.
Local Lemma pair_in {A B:Type} (xs:list A) (ys:list B) x y :
 In x xs -> In y ys -> In (x,y) (pairs xs ys).
Proof.
  intros X Y. apply in_flat_map. exists x. split;[exact X|now apply in_map].
Qed.
Local Fixpoint vectors {A B:Type} (choose:A->list B) (xs:list A) : list (list B) :=
 match xs with
 | []=>[[]]
 | x::ys=>flat_map (fun v=>map (cons v) (vectors choose ys)) (choose x)
 end.
Local Lemma vector_in {A B:Type} choose (xs:list A) (f:A->B) :
 (forall x,In x xs -> In (f x) (choose x)) ->
 In (map f xs) (vectors choose xs).
Proof.
  induction xs as [|x xs IH];intro H;[now left|].
  apply in_flat_map. exists (f x). split;[apply H;now left|].
  cbn [map]. apply in_map,IH. intros y Y. apply H. now right.
Qed.
Local Fixpoint words {A:Type} (alphabet:list A) (bound:nat) : list (list A) :=
 match bound with
 | 0=>[[]]
 | S n=>[]::flat_map (fun x=>map (cons x) (words alphabet n)) alphabet
 end.
Local Lemma word_in {A:Type} (alphabet:list A) n w :
 incl w alphabet -> length w<=n -> In w (words alphabet n).
Proof.
  revert w. induction n as [|n IH];intros [|x xs] H L;try now left.
  - right. apply in_flat_map. exists x. split;[apply H;now left|].
    apply in_map,IH;[intros y Y;apply H;now right|cbn in L;lia].
Qed.

Definition variable_order D := nodup Nat.eq_dec (BoundNames.var_names D).
Definition positive_order D :=
 nodup Nat.eq_dec (flat_map (fun x=>match label D x with
                      | inl _=>[]|inr a=>[a] end) (Wiring.heads D)).
Lemma variable_order_spec D a : In a (variable_order D) <-> occurs D a.
Proof. unfold variable_order. rewrite nodup_In. apply BoundNames.has_name. Qed.
Lemma positive_order_spec D a : In a (positive_order D) <-> positive D a.
Proof.
  unfold positive_order,positive,incoming. rewrite nodup_In,in_flat_map.
  split;intros [x [X L]];exists x;split;[exact X| |exact X|].
  - destruct (label D x);[contradiction|]. destruct L as [->|[]]. easy.
  - rewrite L. now left.
Qed.

(* The entry for a positive deleted variable is either a position
   or a private parameter. The deletion mask distinguishes an unused
   entry of a retained variable from a parameter. *)
Definition row_code := (option (nat*nat) * list (option nat))%type.
Definition test_code := (list nat * list bool * list nat * list row_code)%type.
Definition record_target t c a :=
 if deleted t a then destination t c a else None.
Definition describe_row D t c : row_code :=
 (reserve t c,map (record_target t c) (positive_order D)).
Definition describe_test (D:named) (q:nat->nat) t : test_code :=
 (map (fun x=>q (name D x)) (RootMaps.support D),
  map (deleted t) (variable_order D), pos (sample t),
  map (describe_row D t) (universe (sample t))).

Definition root_order (D:named) := map (name D) (RootMaps.support D).
Definition reservations (D:named) :=
 None::flat_map (fun x=>map (fun k=>Some (name D x,k)) (seq 1 (roots D x)))
                (RootMaps.support D).
Definition row_catalogue D :=
 pairs (reservations D)
   (vectors (fun _=>None::map (@Some nat) (root_order D)) (positive_order D)).
Definition test_catalogue (D:named) : list test_code :=
 let roots_of_D := RootMaps.support D in
 let n := length roots_of_D in
 let assignments := vectors (fun x=>seq 1 (roots D x)) roots_of_D in
 let masks := vectors (fun _=>[true;false]) (variable_order D) in
 let positions := words (root_order D) n in
 let families := words (row_catalogue D) (S n) in
 pairs (pairs (pairs assignments masks) positions) families.

Section Catalogue.
Context {D:named} {q:nat->nat} {t:trial}.
Hypothesis F:family D q t.
Local Lemma within_roots : incl (pos (sample t)) (root_order D).
Proof.
  intros i I. destruct (proj1 (position_set F i) I) as [x [X [<- _]]].
  apply in_map,support_ok. exact X.
Qed.
Local Lemma position_bound : length (pos (sample t)) <= length (RootMaps.support D).
Proof.
  pose proof (NoDup_incl_length (distinct_positions F) within_roots) as B.
  unfold root_order in B. now rewrite length_map in B.
Qed.
Local Lemma row_in c : In c (universe (sample t)) ->
 In (describe_row D t c) (row_catalogue D).
Proof.
  intro C. apply pair_in.
  - pose proof (permitted F c C) as H. unfold allowed in H.
    destruct (reserve t c) as [[i k]|];[|now left].
    destruct H as [_ [x [X [<- K]]]]. right. apply in_flat_map.
    exists x. split;[now apply support_ok|]. apply in_map_iff. exists k. split;[easy|apply in_seq;lia].
  - apply vector_in. intros a A. apply positive_order_spec in A.
    unfold record_target. destruct (deleted t a) eqn:R;[|now left].
    destruct (destination t c a) as [i|] eqn:B;[|now left].
    right. apply in_map,within_roots. exact (@target_live D q t F c a i C R A B).
Qed.

Theorem finite_tests (Q:groups D q) (N:NoDup (universe (sample t))) (S:test_shape D q t) :
 In (describe_test D q t) (test_catalogue D).
Proof.
  unfold describe_test,test_catalogue. apply pair_in.
  - apply pair_in.
    + apply pair_in;apply vector_in.
      * intros x X. apply support_ok in X. specialize (Q x X). apply in_seq. lia.
      * intros a _. destruct (deleted t a);simpl;auto.
    + apply word_in;[exact within_roots|exact position_bound].
  - apply word_in.
    + intros r R. apply in_map_iff in R as [c [<- C]]. now apply row_in.
    + rewrite length_map. pose proof (@test_bound D q t N S). pose proof position_bound. lia.
Qed.
End Catalogue.

(* Faithfulness: identify the c-th ordered copy with its counterpart.
   Only entries outside the graph, or choices with no incoming edge,
   have been discarded. *)
Definition same_row D t u c d :=
 reserve t c=reserve u d /\
 forall a,positive D a -> deleted t a=true -> destination t c a=destination u d a.
Definition same_description (D:named) (q:nat->nat) t (r:nat->nat) u :=
 (forall x,rooted D x -> q (name D x)=r (name D x)) /\
 (forall a,occurs D a -> deleted t a=deleted u a) /\
 pos (sample t)=pos (sample u) /\
 Forall2 (same_row D t u) (universe (sample t)) (universe (sample u)).
Local Lemma maps_agree {A B:Type} (f g:A->B) xs :
 map f xs=map g xs <-> forall x,In x xs -> f x=g x.
Proof.
  split;[|apply map_ext_in].
  intros H x I. destruct (In_nth_error _ _ I) as [n J].
  apply (f_equal (fun l=>nth_error l n)) in H. now rewrite !nth_error_map,J in H;injection H.
Qed.
Local Lemma parallel_maps {A B:Type} (f g:A->B) (R:A->A->Prop)
 (H:forall x y,f x=g y <-> R x y) xs ys :
 map f xs=map g ys <-> Forall2 R xs ys.
Proof.
  split.
  - revert ys. induction xs as [|x xs IH];intros [|y ys] E;try discriminate;constructor.
    + apply H. now injection E.
    + apply IH. now injection E.
  - induction 1;[easy|]. cbn. now rewrite (proj2 (H _ _) H0),IHForall2.
Qed.
Local Lemma from_positive (D:named) a : positive D a -> occurs D a.
Proof.
  intros [x [X L]]. exists x. split;[exact (incoming_live (well D) _ X)|exact L].
Qed.
Local Lemma row_match (D:named) t u
 (A:forall a,occurs D a -> deleted t a=deleted u a) c d :
 describe_row D t c=describe_row D u d <-> same_row D t u c d.
Proof.
  unfold describe_row,same_row,row_code. rewrite pair_equal_spec,maps_agree. split.
  - intros [B H]. split;[exact B|]. intros a P T.
    specialize (H a (proj2 (positive_order_spec D a) P)).
    unfold record_target in H. now rewrite <- (A _ (from_positive D P)),T in H.
  - intros [B H]. split;[exact B|]. intros a P. apply positive_order_spec in P.
    unfold record_target. rewrite <- (A _ (from_positive D P)).
    destruct (deleted t a) eqn:T;[now apply H|easy].
Qed.
Theorem description_iff D q t r u :
 describe_test D q t=describe_test D r u <-> same_description D q t r u.
Proof.
  unfold describe_test,same_description,test_code. rewrite !pair_equal_spec,!maps_agree.
  split.
  - intros [[[Q A] P] B].
    assert (V:forall a,occurs D a -> deleted t a=deleted u a)
      by (intros a H;apply A;now apply variable_order_spec).
    split;[intros x X;apply Q;now apply support_ok|]. split;[exact V|].
    split;[exact P|]. now apply (proj1 (parallel_maps _ _ _ (row_match D t u V) _ _)).
  - intros [Q [A [P B]]]. split.
    + split;[|exact P]. split;[intros x X;apply Q;now apply support_ok|].
      intros a H. apply A. now apply variable_order_spec.
    + now apply (proj2 (parallel_maps _ _ _ (row_match D t u A) _ _)).
Qed.

(* The ordered correspondence induces a bijection on copy names. *)
Definition correspondence D t u (h:nat->nat) :=
 map h (universe (sample t))=universe (sample u) /\
 (forall c d,In c (universe (sample t)) -> In d (universe (sample t)) ->
            h c=h d -> c=d) /\
 (forall a,occurs D a -> deleted t a=deleted u a) /\
 (forall c,In c (universe (sample t)) -> same_row D t u c (h c)).

Local Lemma row_function (R:nat->nat->Prop) l v :
 Forall2 R l v -> NoDup l -> NoDup v ->
 exists h,map h l=v /\
 (forall c d,In c l -> In d l -> h c=h d -> c=d) /\
 (forall c,In c l -> R c (h c)).
Proof.
  induction 1 as [|x y xs ys H T IH];intros N M.
  - exists (fun i=>i). split;[easy|]. split;[auto|contradiction].
  - inversion N as [|a b X U]; inversion M as [|s t Y V];subst.
    destruct (IH U V) as [f [F [J A]]].
    set (h:=fun z=>if Nat.eq_dec z x then y else f z).
    assert (B:h x=y) by (unfold h;destruct Nat.eq_dec;congruence).
    assert (C:forall z,In z xs -> h z=f z).
    { intros z Z. unfold h. destruct (Nat.eq_dec z x) as [->|];[contradiction|easy]. }
    assert (K:forall z,In z xs -> y<>h z).
    { intros z Z E. apply Y. rewrite <-F,E,C;[now apply in_map|easy]. }
    exists h. split.
    + cbn [map]. now rewrite B,(map_ext_in _ _ xs C),F.
    + split.
      * intros c d [<-|P] [<-|Q] E;[easy| | |].
        -- rewrite B in E. contradiction (K _ Q E).
        -- rewrite B in E. contradiction (K _ P (eq_sym E)).
        -- rewrite (C c P),(C d Q) in E. now apply J.
      * intros c [<-|P];[now rewrite B|now rewrite C;auto].
Qed.
Theorem copy_correspondence D q t r u :
 NoDup (universe (sample t)) -> NoDup (universe (sample u)) ->
 describe_test D q t=describe_test D r u -> exists h,correspondence D t u h.
Proof.
  intros N M E. apply description_iff in E as [_ [A [_ H]]].
  destruct (row_function H N M) as [h [B [C K]]]. now exists h.
Qed.

Lemma retained_hits D q t r u h (F:family D q t) (G:family D r u)
 (E:describe_test D q t=describe_test D r u) (C:correspondence D t u h)
 c i (X:In c (universe (sample t))) (I:In i (pos (sample t))) :
 hits (sample t) c i=hits (sample u) (h c) i.
Proof.
  destruct C as [L [_ [A J]]]. destruct (J _ X) as [S K].
  apply description_iff in E as [_ [_ [P _]]].
  assert (Y:In (h c) (universe (sample u))) by (rewrite <-L;now apply in_map).
  assert (W:In i (pos (sample u))) by (now rewrite <-P).
  apply Wiring.equal_booleans.
  rewrite (cover_test F c i X I),(cover_test G _ _ Y W).
  unfold touched. rewrite S. split;intros [B|[a [R [U T]]]];try now left.
  - right. exists a. rewrite <- (A _ (from_positive D U)), <- (K _ U R). auto.
  - right. exists a. rewrite <- (A _ (from_positive D U)) in R. rewrite (K _ U R). auto.
Qed.

(* The parameter paired with a positive deleted variable a in copy c
   has identity (c,a); the concrete spelling is fresh on each side.
   The row correspondence induces a bijection of the used spellings. *)
Definition parameter_match D t (p p':nat->nat->nat) (h:nat->nat) v w :=
 exists c a, In c (universe (sample t)) /\ active D t c a /\
             v=p c a /\ w=p' (h c) a.
Local Lemma active_iff (D:named) t u h (C:correspondence D t u h) c a
 (X:In c (universe (sample t))) : active D t c a <-> active D u (h c) a.
Proof.
  destruct C as [_ [_ [A J]]]. destruct (J _ X) as [_ K]. unfold active.
  split;intros [R [P T]].
  - rewrite <- (A _ (from_positive D P)),<- (K _ P R). auto.
  - rewrite <- (A _ (from_positive D P)) in R. rewrite (K _ P R). auto.
Qed.
Theorem parameter_bijection (D E:named) t u p p' h
 (C:correspondence D t u h) (P:private D E p) (Q:private D E p') :
 (forall v,In v (params D t p (universe (sample t))) ->
   exists! w,In w (params D u p' (universe (sample u))) /\ parameter_match D t p p' h v w) /\
 (forall w,In w (params D u p' (universe (sample u))) ->
   exists! v,In v (params D t p (universe (sample t))) /\ parameter_match D t p p' h v w).
Proof.
  pose proof (proj1 C) as L. pose proof (proj1 (proj2 C)) as J.
  split.
  - intros v V. apply params_spec in V as [c [a [X [A ->]]]].
    exists (p' (h c) a). split.
    + split;[apply params_spec;exists (h c),a|now exists c,a].
      split;[rewrite <-L;now apply in_map|]. split;[|easy].
      now apply (proj1 (@active_iff D t u h C c a X)).
    + intros w [_ (d&b&Y&B&T&->)].
      destruct (proj2 (proj2 P) _ _ _ _ T) as [-> ->]. easy.
  - intros w W. apply params_spec in W as [d [a [Y [B ->]]]].
    rewrite <- L in Y. apply in_map_iff in Y as [c [<- X]].
    apply (proj2 (@active_iff D t u h C c a X)) in B.
    exists (p c a). split.
    + split;[apply params_spec|];now exists c,a.
    + intros v [_ (d&b&Y&A&->&T)].
      destruct (proj2 (proj2 Q) _ _ _ _ T) as [U ->].
      now rewrite (J _ _ X Y U).
Qed.
