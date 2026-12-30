(* Simultaneous injective variable changes on complete families of
   frames. The inverse is selected by finite search on the two inputs.
   Outside labels can be arbitrary and need no inverse. *)
From Coq Require Import List Arith Bool Lia.
Require Import Sharing Indexed Interface Frames Single Stack BoundNames Hygiene
 Occurrence89.
Set Implicit Arguments.

Definition back_on (f:nat->nat) (l:list nat) (a:nat) :=
 match find (fun b=>f b =? a) l with Some b=>b | None=>0 end.
Lemma back_on_spec f l (I:forall a b,f a=f b->a=b) a (A:In a l) :
 back_on f l (f a)=a.
Proof.
 unfold back_on. destruct (find _ _) eqn:H.
 - apply find_some in H. apply I,Nat.eqb_eq. exact (proj2 H).
 - pose proof (find_none _ _ H _ A) as N.
   change ((f a =? f a)=false) in N. now rewrite Nat.eqb_refl in N.
Qed.

Lemma variable_image f D a (I:forall a b,f a=f b->a=b) :
 occurs (relab f D) (f a) <-> occurs D a.
Proof.
 split;intros [x [X A]];exists x;split;try exact X.
 - exact (letter_inv f I (label D x) (inr a) A).
 - exact (f_equal (letter f) A).
Qed.
Lemma positive_image f D a (I:forall a b,f a=f b->a=b) :
 positive (relab f D) (f a) <-> positive D a.
Proof.
 split;intros [x [X A]];exists x;split;try exact X.
 - exact (letter_inv f I (label D x) (inr a) A).
 - exact (f_equal (letter f) A).
Qed.
Theorem reflect_face f L R (I:forall a b,f a=f b->a=b) :
 face (relnamed f L) (relnamed f R) -> face L R.
Proof.
 intros [A [B [C T]]]. split;[exact A|]. split.
 - intro a. rewrite <- (variable_image f L a I),<- (variable_image f R a I). apply B.
 - split.
   + intro a. rewrite <- (positive_image f L a I),<- (positive_image f R a I). apply C.
   + intros x y H a. specialize (T x y H (f a)).
     split;intro U.
     * exact (letter_inv f I (label R y) (inr a) (proj1 T (f_equal (letter f) U))).
     * exact (letter_inv f I (label L x) (inr a) (proj2 T (f_equal (letter f) U))).
Qed.

Definition rename_plan (f r:nat->nat) (g:plan) : plan :=
 @Build_plan (count g) (nonempty g) (fun a=>remove_label g (r a))
  (outside g) (fun i x=>letter f (mark g i x)) (successors g)
  (fun i a=>redirect g i (r a)) (register g).

Section One.
Variables (f r:nat->nat) (D:named).
Hypothesis J:forall a,occurs D a -> r (f a)=a.
Lemma retained_rename g x (X:live D x) :
 retained (rename_plan f r g) (label (relnamed f D) x)=retained g (label D x).
Proof.
 change (label (relnamed f D) x) with (letter f (label D x)).
 destruct (label D x) as [i|a] eqn:H;[easy|].
 simpl. rewrite J;[easy|exists x;auto].
Qed.
Lemma route_rename g c i x (X:live D x) :
 route (rename_plan f r g) (relnamed f D) c i x=route g D c i x.
Proof.
 unfold route. change (label (relnamed f D) x) with (letter f (label D x)).
 destruct (label D x) as [k|a] eqn:H;[easy|].
 simpl. rewrite J;[easy|exists x;auto].
Qed.
Lemma addr_rename g i a : valid_address g D i a ->
 valid_address (rename_plan f r g) (relnamed f D) i a.
Proof.
 destruct a as [n|z];[|auto].
 intros [x [X [A B]]]. exists x. split;[exact X|]. split;[exact A|].
 now rewrite retained_rename by exact (proj1 X).
Qed.
Lemma used_rename a (A:positive (relnamed f D) a) :
 positive D (r a).
Proof.
 destruct A as [x [X H]]. change (letter f (label D x)=inr a) in H.
 destruct (label D x) as [i|b] eqn:K;[discriminate|].
 simpl in H. injection H as <-. rewrite J.
 - exists x;split;auto.
 - exists x. split;[exact (incoming_live (well D) x X)|auto].
Qed.
Lemma render_rename g P c (A:renders g D P c) :
 renders (rename_plan f r g) (relnamed f D) (relnamed f P) c.
Proof.
 constructor.
 - exact (owner_ok A).
 - intros i a X Y Z. apply addr_rename. exact (@used _ _ _ _ A i (r a) X (used_rename Y) Z).
 - intros i x X Y Z. rewrite retained_rename in Z by exact Y.
   destruct (inside_data A x X Y Z) as [U [V W]].
   split;[exact U|]. split;[exact (f_equal (letter f) V)|].
   change (args P (copy c i x)=map (route (rename_plan f r g) (relnamed f D) c i) (args D x)).
   rewrite W. apply map_ext_in. intros y H. symmetry. apply route_rename.
   exact (closed_args (well D) _ _ Y H).
 - intros i z X Y. destruct (outside_data A z X Y) as [U [V [W T]]].
   split;[exact U|]. split;[exact (f_equal (letter f) V)|].
   split;[exact W|]. intros a H. apply addr_rename,T;auto.
 - intros u U. destruct (exhaustive A u U) as [i [I [[x [X [K M]]]|[z [Z T]]]]].
   + exists i;split;[exact I|]. left;exists x. split;[exact X|].
     split;[now rewrite retained_rename by exact X|exact M].
   + exists i;split;[exact I|]. right;exists z;auto.
 - exact (root_out A).
 - intros n a k T. destruct (@root_in _ _ _ _ A n a k T) as [V R].
   split;[apply addr_rename;exact V|exact R].
Qed.
Lemma drawn_rename g P (A:drawn g D P) :
 drawn (rename_plan f r g) (relnamed f D) (relnamed f P).
Proof.
 destruct A as [c [R [B T]]]. exists c. split;[exact (render_rename R)|].
 split;[|exact T]. intros i j a b [X A] [Y K] H.
 apply B;[split;[exact X|]|split;[exact Y|]|exact H].
 - destruct a as [u|z];[|exact A]. destruct A as [U V].
   split;[exact U|]. now rewrite retained_rename in V by exact U.
 - destruct b as [u|z];[|exact K]. destruct K as [U V].
   split;[exact U|]. now rewrite retained_rename in V by exact U.
Qed.
Lemma family_rename g P (A:family_draw g D P) :
 family_draw (rename_plan f r g) (relnamed f D) (relnamed f P).
Proof.
 intros i I. destruct (A i I) as [U [B C]]. exists (relnamed f U).
 split;[exact (drawn_rename B)|exact (relab_index f C)].
Qed.
Lemma support_rename g (A:supported g D) :
 supported (rename_plan f r g) (relnamed f D).
Proof.
 intros x X K. rewrite retained_rename in K by exact (proj1 X).
 destruct (A x X K) as [H|[i [I [U|[b [M [[y [Y L]] T]]]]]]].
 - left;exact H.
 - right;exists i. split;[exact I|left;exact U].
 - assert (B:r (f b)=b) by (apply J;exists y;split;[exact (incoming_live (well D) y Y)|auto]).
   right. exists i. split;[exact I|]. right. exists (f b).
   cbn [rename_plan remove_label redirect]. rewrite B. split;[exact M|].
   split;[|exact T]. exists y. split;[exact Y|exact (f_equal (letter f) L)].
Qed.
End One.

Theorem rename_inner f L R D E (I:forall a b,f a=f b->a=b) :
 inner_plan L R D E ->
 inner_plan (relnamed f L) (relnamed f R) (relnamed f D) (relnamed f E).
Proof.
 intros [g [S [A B]]]. set (r:=back_on f (var_names L++var_names R)).
 assert (X:forall a,occurs L a -> r (f a)=a).
 { intros a U. apply back_on_spec;auto. apply in_or_app. left;apply has_name;exact U. }
 assert (Y:forall a,occurs R a -> r (f a)=a).
 { intros a U. apply back_on_spec;auto. apply in_or_app. right;apply has_name;exact U. }
 exists (rename_plan f r g). split;[exact (@support_rename f r L X g S)|].
 split;[exact (@family_rename f r L X g D A)|exact (@family_rename f r R Y g E B)].
Qed.
