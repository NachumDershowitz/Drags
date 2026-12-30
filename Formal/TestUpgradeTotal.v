(* Total deletion without merging the named root registers.  Every surviving
   input variable gets one external value node and, separately, a node per
   surviving input root name.  This works even for isolated sprouts. *)
From Coq Require Import List Arith Bool Lia.
Require Import Sharing Indexed Interface Frames Draw Stack Composition RootMaps.
Require BoundNames.
Import ListNotations.
Set Implicit Arguments.

Definition table (f:plan) (D:named) (L:nat -> option nat) (V:list nat) :=
 (forall n a, L n=Some a <-> exists x, rooted D x /\ name D x=n /\
                   label D x=inr a /\ remove_label f a=false) /\
 (forall a, In a V <-> occurs D a /\ remove_label f a=false).

Lemma make_table f D : exists L V, table f D L V.
Proof.
 exists (fun n=> if in_dec Nat.eq_dec n (map (name D) (RootMaps.support D))
        then match label D (seek D n) with inl _=>None
              |inr a=>if remove_label f a then None else Some a end
        else None),
        (filter (fun a=>negb (remove_label f a)) (BoundNames.var_names D)).
 split.
 - intros n a. destruct (in_dec Nat.eq_dec n _) as [H|H].
   + apply in_map_iff in H as [x [<- X]]. apply support_ok in X. rewrite (lookup _ X).
     split.
     * destruct (label D x) as [|b] eqn:E;[discriminate|].
       destruct (remove_label f b) eqn:B;[discriminate|]. intro T. inversion T;subst. now exists x.
     * intros [y [Y [N [E A]]]]. rewrite <- (distinct D Y X N), E,A. reflexivity.
   + split;[discriminate|]. intros [x [X [<- _]]]. exfalso. apply H,in_map,support_ok;auto.
 - intro a. now rewrite filter_In,BoundNames.has_name,negb_true_iff.
Qed.

Lemma table_face f D E L V : face D E -> table f D L V -> table f E L V.
Proof.
 intros F [A B]. split.
 - intros n a. rewrite A. split.
   + intros [x [X [N [U K]]]]. destruct (proj1 (proj1 F) x X) as [y M].
     exists y. rewrite <- (proj1 (proj2 (proj2 M))), <- (proj2 (proj2 (proj2 F)) _ _ M a).
     exact (conj (proj1 (proj2 M)) (conj N (conj U K))).
   + intros [y [Y [N [U K]]]]. destruct (proj2 (proj1 F) y Y) as [x M].
     exists x. rewrite (proj1 (proj2 (proj2 M))), (proj2 (proj2 (proj2 F)) _ _ M a).
     exact (conj (proj1 M) (conj N (conj U K))).
 - intros a. now rewrite B, (proj1 (proj2 F)).
Qed.

Definition moved (L:nat -> option nat) (a:address) : address :=
 match a with inl n=> match L n with Some _=>inr (new (old n)) |None=>inl n end
 |inr z=>inr (old z) end.
Lemma moved_inj L u v : moved L u=moved L v -> u=v.
Proof.
 destruct u as [n|z],v as [m|w];unfold moved,old,new.
 - destruct (L n),(L m);intro X;try discriminate;injection X as X;f_equal;lia.
 - destruct (L n);intro X;try discriminate;injection X as X;lia.
 - destruct (L m);intro X;try discriminate;injection X as X;lia.
 - intro X;injection X as X;f_equal;lia.
Qed.

Definition transport_plan (f:plan) (L:nat->option nat) (V:list nat) :=
 @Build_plan (count f) (nonempty f) (fun _=>true)
 (fun i z=>match unpack z with
   |inl u=>outside f i u
   |inr w=>match unpack w with inl n=>exists a,L n=Some a|inr a=>In a V end end)
 (fun i z=>match unpack z with
   |inl u=>mark f i u
   |inr w=>inr (match unpack w with inl n=>match L n with Some a=>a|None=>0 end|inr a=>a end) end)
 (fun i z=>match unpack z with
   |inl u=>map (moved L) (successors f i u)|inr _=>[] end)
 (fun i a=>if remove_label f a then moved L (redirect f i a) else inr (new (new a)))
 (fun n=>option_map (fun t=>(moved L (fst t),snd t)) (register f n)).

Section Plan.
Context {f:plan} {D:named} {L:nat->option nat} {V:list nat}.
Let g:=transport_plan f L V.
Variable W:table f D L V.
Local Lemma var_name x a : rooted D x -> label D x=inr a -> remove_label f a=false ->
 L (name D x)=Some a.
Proof. intros;apply (proj1 W);now exists x. Qed.
Local Lemma function_name x b : rooted D x -> label D x=inl b -> L (name D x)=None.
Proof.
 intros X B. destruct (L (name D x)) eqn:E;auto.
 apply (proj1 W) in E as [y [Y [N [A _]]]]. rewrite (distinct D Y X N) in A. congruence.
Qed.
Local Lemma old_valid i a : valid_address f D i a -> valid_address g D i (moved L a).
Proof.
 destruct a as [n|z].
 - intros [x [X [<- K]]]. cbn [moved]. destruct (label D x) as [b|u] eqn:B.
   + rewrite (function_name X B). exists x. rewrite B;auto.
   + apply negb_true_iff in K. rewrite (var_name X B K). cbn [valid_address g outside transport_plan].
     rewrite odd_r,even_l. exists u. exact (var_name X B K).
 - cbn [valid_address moved outside g transport_plan]. now rewrite even_l.
Qed.
Local Lemma from_reg n a k : register f n=Some (a,k) -> register g n=Some (moved L a,k).
Proof. intro H. cbn [register g transport_plan]. now rewrite H. Qed.
Local Lemma to_reg n a k : register g n=Some (a,k) ->
 exists b, register f n=Some (b,k) /\ a=moved L b.
Proof.
 cbn [register g transport_plan]. destruct (register f n) as [[b r]|] eqn:B;[|discriminate].
 cbn. intro H. inversion H;subst. now exists b.
Qed.
Local Lemma relocated_support (H:supported f D) : supported g D.
Proof.
 intros x X K. destruct (label D x) as [b|a] eqn:B;[|discriminate].
 assert (T:retained f (label D x)=true) by now rewrite B.
 assert (A:moved L (inl (name D x))=inl (name D x)) by (unfold moved;now rewrite (function_name X B)).
 destruct (H x X T) as [[k R]|[i [I [[z [Z J]]|[u [U [P J]]]]]]].
 - left. exists k. rewrite <-A. exact (from_reg _ R).
 - right. exists i. split;[assumption|]. left. exists (old z).
   cbn [outside g transport_plan successors]. rewrite even_l. split;[auto|].
   rewrite <-A. now apply in_map.
 - right. exists i. split;[assumption|]. right. exists u.
   cbn [remove_label g transport_plan redirect]. rewrite U,J,A. auto.
Qed.

Variable T:sound_plan f D.
Local Lemma relocated_sound : sound_plan g D.
Proof.
 constructor.
 - destruct (finite_out T) as [out O].
   pose (N:=filter (fun n=>match L n with Some _=>true |None=>false end)
       (map (name D) (RootMaps.support D))).
   assert (A:forall n,In n N <-> exists a,L n=Some a).
   { intro n. unfold N. rewrite filter_In. split.
     - destruct (L n);[eauto|intuition discriminate].
     - intros [a E]. rewrite E. split;auto. apply (proj1 W) in E as [x [X [<- _]]].
       now apply in_map,support_ok. }
   exists (fun i=>map old (out i) ++ map new (map old N ++ map new V)).
   intros i z I. rewrite in_app_iff. cbn [outside g transport_plan].
   split.
   + pose proof (classify z) as E. destruct (unpack z) as [u|v];rewrite E.
     * intro U. left. apply in_map. now apply O.
     * pose proof (classify v) as F. destruct (unpack v) as [n|a];rewrite F;intro J;
       right;apply in_map,in_or_app; [left;apply in_map,A;auto|right;now apply in_map].
   + intros [U|U];apply in_map_iff in U as [u [<- J]].
     * rewrite even_l. now apply O.
     * rewrite odd_r. apply in_app_iff in J as [J|J];apply in_map_iff in J as [n [<- X]].
       -- rewrite even_l. now apply A.
       -- now rewrite odd_r.
 - destruct (finite_reg T) as [r H]. exists r. intros n a k R.
   destruct (to_reg _ R) as [b [B _]]. eapply H. exact B.
 - intros i a I P _. cbn [redirect g transport_plan].
   destruct (remove_label f a) eqn:R.
   + apply old_valid. exact (@plan_used f D T i a I P R).
   + cbn [valid_address outside g transport_plan]. rewrite !odd_r. apply (proj2 W).
     split;[|auto]. destruct P as [x [X Y]]. exists x;split;[eapply incoming_live;[apply well|exact X]|auto].
 - intros i z a I. cbn [outside successors g transport_plan].
   destruct (unpack z) as [u|b];[|contradiction].
   intros U A. apply in_map_iff in A as [p [<- P]]. apply old_valid.
   eapply plan_edge; eassumption.
 - intros i z a I. cbn [mark outside successors g transport_plan].
   destruct (unpack z) as [u|b];[|easy]. intros U A.
   rewrite (@plan_leaf f D T i u a I U A). reflexivity.
 - intros n a k R. destruct (to_reg _ R) as [b [B ->]].
   destruct (plan_root T _ B) as [Z K]. split; [now apply old_valid|exact K].
 - intros n m a k j R P. destruct (to_reg _ R) as [b [B ->]].
   destruct (to_reg _ P) as [c [C H]]. apply moved_inj in H. subst c.
   eapply plan_inj; eassumption.
 - intros n i k R. destruct (to_reg _ R) as [[j|z] [B A]];[|discriminate].
   cbn [moved] in A. destruct (L j);[discriminate|]. injection A as ->.
   eapply plan_limit;eassumption.
Qed.

Context {X Y:named} {c d:chart}.
Variable B:renders f D X c.
Variable C:renders g D Y d.

(* Related graph vertices agree by provenance for function symbols
   and old outside vertices. Every live leaf of a given variable can
   be paired with every leaf of that variable. *)
Local Definition related u v :=
 (exists i x b,i<count f /\ live D x /\ label D x=inl b /\
                       u=copy c i x /\ v=copy d i x) \/
 (exists i z,i<count f /\ outside f i z /\
                       u=extra c i z /\ v=extra d i (old z)) \/
 (exists a,live X u /\ live Y v /\ label X u=inr a /\ label Y v=inr a).

Local Lemma rel_addr i a (I:i<count f) (A:valid_address f D i a) :
 related (locate c i a) (locate d i (moved L a)).
Proof.
 destruct a as [n|z].
 - destruct A as [x [U [<- K]]].
   cbn [moved locate]. rewrite (owner_ok B U).
   destruct (label D x) as [b|a] eqn:H.
   + rewrite (function_name U H). cbn [locate]. rewrite (owner_ok C U).
     left. exists i,x,b. exact (conj I (conj (proj1 U) (conj H (conj eq_refl eq_refl)))).
   + pose proof (inside_data B x I (proj1 U) ltac:(rewrite H;exact K)) as [Z [J _]].
     apply negb_true_iff in K. pose proof (var_name U H K) as E. rewrite E.
     assert (R:outside g i (new (old (name D x)))).
     { cbn [outside g transport_plan]. rewrite odd_r,even_l. eauto. }
     destruct (outside_data C _ I R) as [Y0 [Y1 _]].
     cbn [mark g transport_plan] in Y1. rewrite odd_r,even_l,E in Y1.
     right;right;exists a. cbn [locate]. rewrite H in J. auto.
 - right;left;exists i,z. auto.
Qed.
Local Lemma var_rel i x a (I:i<count f) (U:live D x)
 (H:label D x=inr a) (K:remove_label f a=false) :
 related (copy c i x) (extra d i (new (new a))).
Proof.
 destruct (inside_data B x I U ltac:(rewrite H;cbn [retained];now rewrite K)) as [R [J _]].
 assert (Z:outside g i (new (new a))).
 { cbn [outside g transport_plan]. rewrite !odd_r. apply (proj2 W);split;[now exists x|auto]. }
 destruct (outside_data C _ I Z) as [A [J' _]].
 cbn [mark g transport_plan] in J'. rewrite !odd_r in J'.
 rewrite H in J. right;right;exists a;auto.
Qed.
Local Lemma rel_arg i x (I:i<count f) (U:incoming D x) :
 related (route f D c i x) (route g D d i x).
Proof.
 unfold route. cbn [g transport_plan remove_label redirect].
 destruct (label D x) as [b|a] eqn:H.
 - left. exists i,x,b. split;auto. split;[eapply incoming_live;[apply well|auto]|auto].
 - destruct (remove_label f a) eqn:K.
   + apply rel_addr;[auto|]. eapply plan_used;[exact T|auto|now exists x|auto].
   + apply var_rel;[auto|eapply incoming_live;[apply well|exact U]|auto|auto].
Qed.


Local Lemma rel_sim : simulation X Y related.
Proof.
 intros u v [[i [x [b [I [U [H [-> ->]]]]]]]|[[i [z [I [Z [-> ->]]]]]|[a [U [R [H J]]]]]].
 - destruct (inside_data B x I U ltac:(now rewrite H)) as [X0 [X1 X2]].
   destruct (inside_data C x I U ltac:(now rewrite H)) as [Y0 [Y1 Y2]].
   split;auto. split;auto. split;[congruence|]. rewrite X2,Y2.
   assert (A:forall y,In y (args D x) -> incoming D y) by (intros y Y0a;eapply on_arg;eauto).
   revert A. generalize (args D x). intros l. induction l;simpl;intros;constructor.
   + apply rel_arg;auto.
   + apply IHl;auto.
 - destruct (outside_data B _ I Z) as [X0 [X1 [X2 X3]]].
   assert (O:outside g i (old z)) by (cbn [outside g transport_plan];now rewrite even_l).
   destruct (outside_data C _ I O) as [Y0 [Y1 [Y2 _]]].
   cbn [mark successors g transport_plan] in Y1,Y2. rewrite even_l in Y1,Y2.
   split;auto. split;auto. split;[congruence|]. rewrite X2,Y2,map_map.
   revert X3. generalize (successors f i z). intros l. induction l;simpl;intros;constructor.
   + apply rel_addr;auto.
   + apply IHl;auto.
 - split;auto. split;auto. split;[congruence|].
   rewrite (leaf (well X) _ U H),(leaf (well Y) _ R J);constructor.
Qed.
Local Lemma forward_value x : live X x -> exists y,bisim X Y x y.
Proof.
 intro U. destruct (exhaustive B x U) as [i [I [[z [Z [K <-]]]|[z [Z <-]]]]].
 - destruct (label D z) as [b|a] eqn:H.
   + exists (copy d i z),related. split;[exact rel_sim|]. left. exists i,z,b;auto.
   + exists (extra d i (new (new a))),related. split;[exact rel_sim|].
     apply var_rel;auto. now apply negb_true_iff.
 - exists (extra d i (old z)),related. split;[exact rel_sim|]. right;left;exists i,z;auto.
Qed.
Local Lemma backward_value y : live Y y -> exists x,bisim X Y x y.
Proof.
 intro U. destruct (exhaustive C y U) as [i [I [[z [Z [K <-]]]|[z [Z <-]]]]].
 - destruct (label D z) as [b|a] eqn:H;[|discriminate].
   exists (copy c i z),related. split;[exact rel_sim|]. left. exists i,z,b;auto.
 - cbn [outside g transport_plan] in Z. pose proof (classify z) as O.
   destruct (unpack z) as [u|v];rewrite O.
   + exists (extra c i u),related. split;[exact rel_sim|]. right;left;exists i,u;auto.
   + pose proof (classify v) as F. destruct (unpack v) as [n|a];rewrite F.
     * destruct Z as [a H]. apply (proj1 W) in H as [x [R [<- [E J]]]].
       exists (copy c i x),related. split;[exact rel_sim|].
       assert (A:valid_address f D i (inl (name D x))) by
          (exists x;split;auto;rewrite E;cbn [retained];now rewrite J).
       pose proof (rel_addr (inl (name D x)) I A) as K.
       cbn [locate moved] in K. rewrite (owner_ok B R),(var_name R E J) in K. exact K.
     * apply (proj2 W) in Z as [[x [R E]] J].
       exists (copy c i x),related. split;[exact rel_sim|].
       now apply var_rel.
Qed.
Local Lemma drawing_index : indexed X Y.
Proof.
 split;[split;[apply forward_value|apply backward_value]|].
 split.
 - split.
   + intros u U. destruct (root_out B U) as [a [R H]].
     destruct (root_in C _ (from_reg _ R)) as [_ [P [N K]]].
     exists (locate d 0 (moved L a)). unfold mates;auto.
   + intros v Y0. destruct (root_out C Y0) as [a [R H]].
     destruct (to_reg _ R) as [b [T0 _]].
     destruct (root_in B _ T0) as [_ [P [N K]]].
     exists (locate c 0 b). unfold mates;auto.
 - intros x y [U [V0 [N M]]].
   destruct (root_out B U) as [a [T0 Y0]].
   destruct (root_out C V0) as [b [H Z]]. rewrite <-N,<-M,(from_reg _ T0) in H.
   inversion H;subst b. rewrite <-Y0,<-Z.
   exists related. split;[exact rel_sim|]. apply rel_addr;[apply nonempty|exact (proj1 (root_in B _ T0))].
Qed.
End Plan.

Theorem total_normal_form D E U V : face D E -> framed D E U V ->
 exists f X Y, supported f D /\ drawn f D X /\ drawn f E Y /\
 indexed U X /\ indexed V Y /\ (forall a,remove_label f a=true).
Proof.
 intros F H. destruct (present F H) as [f [K [A B]]].
 destruct (make_table f D) as [L [Z W]].
 pose proof (plan_sound A) as T. pose proof (relocated_sound W T) as S.
 destruct (plan_drawn S) as [X M]. destruct (plan_available S F) as [Y N].
 exists (transport_plan f L Z), X,Y.
 split;[exact (relocated_support W K)|].
 split;[exact M|]. split;[exact N|].
 pose proof (plan_sound B) as T'.
 destruct A as [c [A _]],B as [d [B _]],M as [e [M _]],N as [h [N _]].
 split;[exact (drawing_index W T A M)|].
 split;[exact (drawing_index (table_face F W) T' B N)|auto].
Qed.
