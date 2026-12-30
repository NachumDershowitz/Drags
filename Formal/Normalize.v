(* Moving every retained variable without a root to the outside.
   Even an isolated leaf must have a representative there, because
   indexed sharing accounts for values in all components. *)
From Coq Require Import List Arith Bool Lia.
Require Import Sharing Indexed RootMaps Interface Frames Draw Stack Composition.
Require BoundNames.
Import ListNotations.
Set Implicit Arguments.

Local Definition at_root D a := exists x, rooted D x /\ label D x=inr a.
Local Lemma root_dec D a : {at_root D a}+{~at_root D a}.
Proof.
  assert (d:forall x y:nat+nat, {x=y}+{x<>y}) by (decide equality; apply Nat.eq_dec).
  destruct (in_dec d (inr a) (map (label D) (RootMaps.support D))) as [H|H].
  - left. apply in_map_iff in H as [x [A X]]. exists x. now apply support_ok in X.
  - right. intros [x [X A]]. apply H. rewrite <- A. apply in_map,support_ok. exact X.
Qed.
Local Definition selected f D (l:list nat) :=
 forall a, In a l -> occurs D a /\ remove_label f a=false /\ ~at_root D a.
Local Lemma select_leaves f D : exists l,
 selected f D l /\ (forall a,occurs D a -> remove_label f a=false ->
 In a l \/ at_root D a).
Proof.
  exists (filter (fun a=>if root_dec D a then false else negb (remove_label f a))
      (BoundNames.var_names D)). split.
  - intros a H. apply filter_In in H as [A R]. apply BoundNames.has_name in A.
    destruct (root_dec D a);[discriminate|]. apply negb_true_iff in R. auto.
  - intros a A R. destruct (root_dec D a) as [X|X];[auto|]. left.
    apply filter_In. split;[now apply BoundNames.has_name|].
    rewrite R. destruct (root_dec D a);[contradiction|easy].
Qed.
Local Lemma selected_face f D E l (F:face D E) (S:selected f D l) : selected f E l.
Proof.
  intros a A. destruct (S a A) as [O [R N]].
  split;[now apply (proj1 (proj2 F) a)|]. split;[assumption|].
  intros [y [Y L]]. destruct (proj2 (proj1 F) y Y) as [x M].
  apply N. exists x. split;[exact (proj1 M)|].
  now apply (proj2 (proj2 (proj2 F)) _ _ M a).
Qed.

Local Definition relocate f (l:list nat) :=
 @Build_plan (count f) (nonempty f)
   (fun a=>if in_dec Nat.eq_dec a l then true else remove_label f a)
   (fun i z=>match unpack z with inl u=>outside f i u | inr a=>In a l end)
   (fun i z=>match unpack z with inl u=>mark f i u | inr a=>inr a end)
   (fun i z=>match unpack z with
             | inl u=>map lift1 (successors f i u) | inr _=>[] end)
   (fun i a=>if in_dec Nat.eq_dec a l then inr (new a) else lift1 (redirect f i a))
   (fun n=>option_map (fun t=>(lift1 (fst t),snd t)) (register f n)).

Section Changes.
Context {f:plan} {D:named} {l:list nat}.
Variable S:selected f D l.
Let g:=relocate f l.

Local Lemma unchanged_root x (X:rooted D x) :
 retained g (label D x)=retained f (label D x).
Proof.
  destruct (label D x) as [n|a] eqn:A;[easy|]. cbn [retained g relocate remove_label].
  destruct (in_dec Nat.eq_dec a l) as [L|L];[|easy].
  exfalso. apply (proj2 (proj2 (S _ L))). now exists x.
Qed.
Local Lemma old_valid i a : valid_address f D i a -> valid_address g D i (lift1 a).
Proof.
  destruct a as [n|z].
  - intros [x [X [N R]]]. exists x. now rewrite (unchanged_root X).
  - cbn [valid_address lift1 outside g relocate]. now rewrite even_l.
Qed.
Local Lemma from_reg n a k : register f n=Some (a,k) -> register g n=Some (lift1 a,k).
Proof. intro H. cbn [register g relocate]. now rewrite H. Qed.
Local Lemma to_reg n a k : register g n=Some (a,k) ->
 exists b, register f n=Some (b,k) /\ a=lift1 b.
Proof.
  cbn [register g relocate]. destruct (register f n) as [[b r]|] eqn:B;[|discriminate].
  cbn. intro H. inversion H;subst. now exists b.
Qed.
Local Lemma relocated_support (H:supported f D) : supported g D.
Proof.
  intros x X T. rewrite (unchanged_root X) in T.
  destruct (H x X T) as [[k R]|[i [I [[z [Z B]]|[a [A [P B]]]]]]].
  - left. exists k. exact (from_reg _ R).
  - right. exists i. split;[assumption|]. left. exists (old z).
    cbn [outside g relocate successors]. rewrite even_l. split;[assumption|].
    apply (in_map lift1) in B. exact B.
  - right. exists i. split;[assumption|]. right. exists a.
    cbn [remove_label g relocate redirect]. destruct (in_dec Nat.eq_dec a l) as [L|L].
    + rewrite (proj1 (proj2 (S _ L))) in A. discriminate.
    + rewrite B. auto.
Qed.

Variable T:sound_plan f D.

Local Lemma relocated_sound : sound_plan g D.
Proof.
  constructor.
  - destruct (finite_out T) as [out F].
    exists (fun i=>map old (out i) ++ map new l).
    intros i z I. rewrite in_app_iff. cbn [outside g relocate].
    split.
    + pose proof (classify z) as W. destruct (unpack z) as [u|a];rewrite W.
      * intro U. left. apply in_map. now apply F.
      * intro A. right. now apply in_map.
    + intros [A|A]; apply in_map_iff in A as [x [<- X]].
      * rewrite even_l. now apply F.
      * now rewrite odd_r.
  - destruct (finite_reg T) as [r H]. exists r. intros n a k R.
    destruct (to_reg _ R) as [b [B _]]. eapply H. exact B.
  - intros i a I P. cbn [remove_label redirect g relocate].
    destruct (in_dec Nat.eq_dec a l) as [L|L].
    + cbn [valid_address outside g relocate]. now rewrite odd_r.
    + intro R. apply old_valid. exact (@plan_used f D T i a I P R).
  - intros i z a I. cbn [outside successors g relocate].
    destruct (unpack z) as [u|b];[|contradiction].
    intros U A. apply in_map_iff in A as [p [<- P]]. apply old_valid.
    eapply plan_edge; eassumption.
  - intros i z a I. cbn [mark outside successors g relocate].
    destruct (unpack z) as [u|b];[|easy]. intros U A.
    rewrite (@plan_leaf f D T i u a I U A). reflexivity.
  - intros n a k R. destruct (to_reg _ R) as [b [B ->]].
    destruct (plan_root T _ B) as [V K]. split; [now apply old_valid|exact K].
  - intros n m a k j R P. destruct (to_reg _ R) as [b [B ->]].
    destruct (to_reg _ P) as [c [C W]]. apply fresh_old in W. subst c.
    eapply plan_inj; eassumption.
  - intros n i k R. destruct (to_reg _ R) as [[j|z] [B A]];[|discriminate].
    injection A as ->. eapply plan_limit; eassumption.
Qed.

(* Reinterpret the drawing as one of the old plan. The resulting
   chart may identify several equal unrooted leaves. *)
Local Definition back (c:chart) :=
 {| owner:=owner c;
    copy:=fun i x=>match label D x with
      | inl _=>copy c i x
      | inr a=>if in_dec Nat.eq_dec a l then extra c i (new a) else copy c i x
      end;
    extra:=fun i z=>extra c i (old z) |}.

Context {X:named} {c:chart}.
Variable B:renders g D X c.
Local Lemma back_loc i a (A:valid_address f D i a) :
 locate (back c) i a=locate c i (lift1 a).
Proof.
  destruct a as [n|z];[|reflexivity].
  destruct A as [x [U [<- _]]]. cbn [locate lift1 copy back owner].
  rewrite (owner_ok B U). destruct (label D x) as [h|b] eqn:L;[easy|].
  destruct (in_dec Nat.eq_dec b l) as [H|H];[|easy].
  exfalso. apply (proj2 (proj2 (S b H))). now exists x.
Qed.
Local Lemma back_route i x (I:i<count f) (A:incoming D x) :
 route f D (back c) i x=route g D c i x.
Proof.
  unfold route. cbn [copy back g relocate remove_label redirect].
  destruct (label D x) as [h|a] eqn:L;[easy|].
  destruct (in_dec Nat.eq_dec a l) as [H|H].
  - now rewrite (proj1 (proj2 (S _ H))).
  - destruct (remove_label f a) eqn:R; [|easy].
    apply back_loc. apply (@plan_used f D T i a I);[now exists x|easy].
Qed.
Local Lemma back_inside i x (I:i<count f) (U:live D x) (K:retained g (label D x)=true) :
 copy (back c) i x=copy c i x /\ retained f (label D x)=true.
Proof.
  cbn [copy back]. destruct (label D x) as [h|a];[easy|].
  cbn [retained g relocate remove_label] in K.
  destruct (in_dec Nat.eq_dec a l);[discriminate|auto].
Qed.
Local Lemma back_render : renders f D X (back c).
Proof.
  constructor.
  - intros x U. exact (owner_ok B U).
  - intros i a I P R. eapply plan_used;eassumption.
  - intros i x I U K.
    destruct (retained g (label D x)) eqn:W.
    + rewrite (proj1 (back_inside x I U W)).
      destruct (inside_data B x I U W) as [Z [L A]].
      split;[exact Z|]. split;[exact L|]. rewrite A.
      apply map_ext_in. intros y Y. symmetry. apply back_route;[exact I|].
      apply in_flat_map. now exists x.
    + cbn [copy back]. destruct (label D x) as [h|a] eqn:L;[discriminate|].
      cbn [retained g relocate remove_label] in K,W.
      destruct (in_dec Nat.eq_dec a l) as [A|A]; [|congruence].
      assert (O:outside g i (new a)) by (cbn [outside g relocate]; now rewrite odd_r).
      destruct (outside_data B _ I O) as [Z [V [R _]]].
      cbn [mark successors g relocate] in V,R. rewrite odd_r in V,R.
      rewrite (leaf (well D) _ U L). auto.
  - intros i z I Z.
    assert (O:outside g i (old z)) by (cbn [outside g relocate];now rewrite even_l).
    destruct (outside_data B _ I O) as [U [L [A _]]].
    cbn [mark successors g relocate] in L,A. rewrite even_l in L,A.
    split;[exact U|]. split;[exact L|]. split.
    + cbn [extra back]. rewrite A,map_map. apply map_ext_in.
      intros a H. symmetry. apply back_loc. eapply plan_edge; eassumption.
    + intros a H. eapply plan_edge; eassumption.
  - intros u V. destruct (exhaustive B u V) as [i [I H]]. exists i. split;[exact I|].
    destruct H as [[x [U [K <-]]]|[z [Z <-]]].
    + left. exists x. destruct (back_inside x I U K). auto.
    + cbn [outside g relocate] in Z. pose proof (classify z) as O.
      destruct (unpack z) as [v|a];rewrite O.
      * right. exists v. auto.
      * destruct (S _ Z) as [[x [U L]] [K _]].
        left. exists x. split;[exact U|]. cbn [copy back]. rewrite L.
        cbn [retained]. rewrite K. destruct (in_dec Nat.eq_dec a l);[easy|contradiction].
  - intros u U. destruct (root_out B U) as [a [A L]].
    destruct (to_reg _ A) as [b [R ->]]. exists b. split;[exact R|].
    rewrite back_loc;[exact L|exact (proj1 (plan_root T _ R))].
  - intros n a k R. pose proof (proj1 (plan_root T _ R)) as A.
    split;[exact A|]. rewrite (back_loc 0 a A).
    exact (proj2 (root_in B _ (from_reg _ R))).
Qed.
End Changes.

Theorem normalize D E U V : face D E -> framed D E U V ->
 exists f X Y, supported f D /\ drawn f D X /\ drawn f E Y /\
 indexed U X /\ indexed V Y /\
 (forall a, occurs D a -> remove_label f a=false ->
            exists x, rooted D x /\ label D x=inr a).
Proof.
  intros F H. destruct (present F H) as [f [K [A B]]].
  destruct (select_leaves f D) as [l [S P]].
  pose proof (plan_sound A) as T. pose proof (plan_sound B) as T'.
  pose proof (relocated_sound S T) as W.
  destruct (plan_drawn W) as [X M]. destruct (plan_available W F) as [Y N].
  exists (relocate f l), X,Y.
  split;[exact (relocated_support S K)|].
  split;[exact M|]. split;[exact N|].
  destruct A as [c [A _]],B as [d [B _]],M as [e [M _]],N as [h [N _]].
  split;[exact (frames_preserve A (back_render S T M) (named_refl D))|].
  split;[exact (frames_preserve B (back_render (selected_face F S) T' N) (named_refl E))|].
  intros a O. cbn [remove_label relocate]. destruct (in_dec Nat.eq_dec a l) as [R|R].
  - discriminate.
  - intro J. destruct (P _ O J);[contradiction|assumption].
Qed.
