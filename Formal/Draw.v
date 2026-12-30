(* Constructive realization of finite frame lists. *)
From Coq Require Import List Arith Lia Arith.Cantor.
Require Import Sharing Indexed RootMaps Interface Frames.
Import ListNotations.
Set Implicit Arguments.
Record sound_plan (f:plan) (D:named) : Prop := {
 finite_out : exists out:nat->list nat, forall i z,i<count f -> (outside f i z <-> In z (out i));
 finite_reg : exists l:list nat, forall n a k,register f n=Some (a,k) -> In n l;
 plan_used : forall i a,i<count f -> positive D a -> remove_label f a=true ->
              valid_address f D i (redirect f i a);
 plan_edge : forall i z a,i<count f -> outside f i z -> In a (successors f i z) ->
              valid_address f D i a;
 plan_leaf : forall i z a,i<count f -> outside f i z -> mark f i z=inr a ->
              successors f i z=[];
 plan_root : forall n a k,register f n=Some (a,k) -> valid_address f D 0 a /\ 0<k;
 plan_inj : forall n m a k j,register f n=Some (a,k) -> register f m=Some (a,j) -> n=m;
 plan_limit : limits f D
}.

Lemma valid_mate f D E i a : face D E -> valid_address f D i a -> valid_address f E i a.
Proof.
 intros F. destruct a as [n|z];[|auto]. intros [x [X [<- T]]].
 destruct (proj1 (proj1 F) x X) as [y M].
 exists y. rewrite <- (retained_pair f F M). destruct M as [_ [V [H _]]]. auto.
Qed.
Lemma transfer_sound f D E (S:sound_plan f D) (F:face D E) : sound_plan f E.
Proof.
 destruct S as [A B C L H T J K]. constructor;auto.
 - intros. apply (valid_mate _ _ _ F). apply C;auto. apply (proj1 (proj2 (proj2 F)) a);auto.
 - intros. apply (valid_mate _ _ _ F). eapply L;eauto.
 - intros n a k X. destruct (T _ _ _ X). split;[eapply valid_mate;eauto|auto].
 - intros n i k Z. destruct (K _ _ _ Z) as [x [X [U V]]].
   destruct (proj1 (proj1 F) x X) as [y [_ [Y [N W]]]]. exists y. split;auto. split;congruence || lia.
Qed.
Definition tag (a:address) :=
 match a with inl x=>to_nat (0,x) | inr z=>to_nat (1,z) end.
Definition untag (u:nat) : address :=
 match of_nat u with (0,x)=>inl x | (_,z)=>inr z end.
Lemma untag_tag a : untag (tag a)=a.
Proof. destruct a;unfold tag,untag;now rewrite cancel_of_to. Qed.
Definition enc i a := to_nat (i,tag a).
Definition dec (u:nat) := let '(i,z):=of_nat u in (i,untag z).
Lemma dec_enc i a : dec (enc i a)=(i,a).
Proof. unfold dec,enc;now rewrite cancel_of_to,untag_tag. Qed.
Definition standard (D:named) := {|copy:=fun i x=>enc i (inl x);
  extra:=fun i x=>enc i (inr x);owner:=seek D|}.
Lemma faithful f (D:named) : embeds f D (standard D).
Proof.
 intros i j a b X Y T. assert (H:enc i a=enc j b) by (destruct a,b;exact T).
 apply (f_equal dec) in H. rewrite !dec_enc in H;inversion H;auto.
Qed.
Lemma locate_inj f D i a b (A:valid_address f D i a) (B:valid_address f D i b) :
 locate (standard D) i a=locate (standard D) i b -> a=b.
Proof.
 intro T. apply (f_equal dec) in T. destruct a as [n|x],b as [m|y];
 cbn [locate copy standard owner extra] in T; rewrite !dec_enc in T;try discriminate.
 - destruct A as [u [U [<- _]]],B as [v [V [<- _]]].
   rewrite (lookup _ U),(lookup _ V) in T. inversion T;auto.
 - inversion T;auto.
Qed.
Section Build.
Context {f:plan} {D:named} (out:nat->list nat) (l:list nat).
Hypotheses (S:sound_plan f D)
 (O:forall i z, i<count f -> (outside f i z <-> In z (out i)))
 (L:forall n a k,register f n=Some (a,k) -> In n l).
Let c:=standard D.
Definition row i := map (copy c i) (filter (fun x=>retained f (label D x)) (verts D)) ++
                     map (extra c i) (out i).
Definition nodes := nodup Nat.eq_dec (flat_map row (seq 0 (count f))).
Lemma nodes_in u : In u nodes <-> exists i,i<count f /\
    ((exists x,live D x /\ retained f (label D x)=true /\ copy c i x=u) \/
     (exists z,outside f i z /\ extra c i z=u)).
Proof.
 unfold nodes. rewrite nodup_In,in_flat_map. split.
 - intros [i [I X]]. apply in_seq in I. exists i. split;[lia|].
   unfold row in X. apply in_app_iff in X. destruct X as [X|X];apply in_map_iff in X;
   destruct X as [x [E Y]].
   + left. exists x. apply filter_In in Y. tauto.
   + right. exists x. rewrite (@O i x ltac:(lia));auto.
 - intros [i [I X]]. exists i. split;[apply in_seq;lia|].
   unfold row. apply in_app_iff. destruct X as [[x [U [T <-]]]|[z [Z <-]]].
   + left. apply in_map,filter_In;auto.
   + right. apply in_map,O;auto.
Qed.
Lemma located i a : i<count f -> valid_address f D i a -> In (locate c i a) nodes.
Proof.
 intros I A;apply nodes_in;exists i;split;auto.
 destruct a as [n|z].
 - destruct A as [x [X [<- K]]]. left. exists x. split;[exact (proj1 X)|].
   cbn [locate owner c standard]. rewrite (lookup _ X);auto.
 - right;exists z;auto.
Qed.

Definition nametest u n :=
 match register f n with
 | Some (a,_)=>Nat.eqb (locate c 0 a) u | None=>false
 end.
Definition nameof u := match find (nametest u) l with Some n=>n | _=>0 end.
Definition amount u :=
 match register f (nameof u) with
 | Some (a,k)=>if Nat.eqb (locate c 0 a) u then k else 0
 | None=>0 end.
Lemma recorded n a k (A:register f n=Some (a,k)) :
 nameof (locate c 0 a)=n /\ amount (locate c 0 a)=k.
Proof.
 set (u:=locate c 0 a).
 assert (B:nameof u=n).
 { unfold nameof. destruct (find (nametest u) l) as [m|] eqn:T.
   - apply find_some in T;destruct T as [_ T]. unfold nametest in T.
     destruct (register f m) as [[b j]|] eqn:R;try discriminate. apply Nat.eqb_eq in T.
     assert (Y:b=a) by (exact (@locate_inj f D 0 b a (proj1 (plan_root S _ R))
        (proj1 (plan_root S _ A)) T)).
     subst b. eapply plan_inj;[exact S|exact R|exact A].
   - pose proof (find_none _ _ T n (L _ A)) as N. unfold nametest in N.
     rewrite A,Nat.eqb_refl in N;discriminate. }
 unfold amount. rewrite B,A,Nat.eqb_refl;auto.
Qed.
Lemma amount_pos u : 0<amount u ->
 exists a,register f (nameof u)=Some (a,amount u) /\ locate c 0 a=u.
Proof.
 unfold amount. destruct (register f (nameof u)) as [[a k]|] eqn:H;[|lia].
 destruct (Nat.eqb (locate c 0 a) u) eqn:T;[|lia].
 intro. exists a;split;auto. apply Nat.eqb_eq;auto.
Qed.
Definition symb u :=
 match dec u with (i,inl x)=>label D x | (i,inr z)=>mark f i z end.
Definition succ u :=
 match dec u with (i,inl x)=>map (route f D c i) (args D x)
                 | (i,inr z)=>map (locate c i) (successors f i z) end.
Definition result := Graph nodes symb succ amount.
Lemma route_live i x : i<count f -> incoming D x -> In (route f D c i x) nodes.
Proof.
 intros I X. pose proof (incoming_live (well D) x X) as J.
 unfold route. destruct (label D x) as [b|a] eqn:H.
 - apply nodes_in. exists i. split;auto. left. exists x;rewrite H;auto.
 - destruct (remove_label f a) eqn:R.
   + apply located;auto. apply (plan_used S);auto;exists x;auto.
   + apply nodes_in. exists i. split;auto. left. exists x;rewrite H;unfold retained;rewrite R;auto.
Qed.
Lemma result_ok : graph_ok result.
Proof.
 constructor;[apply NoDup_nodup| |].
 - intros x y X. change (In y (succ x) -> In y nodes).
   apply nodes_in in X. destruct X as [i [I [[z [Z [K <-]]]|[z [Z <-]]]]];
    unfold succ;cbn [c standard copy extra];rewrite dec_enc;intro T;apply in_map_iff in T;destruct T as [a [<- A]].
   + apply route_live;auto. apply in_flat_map;exists z;auto.
   + apply located;auto;eapply plan_edge;eauto.
 - intros x a X. change (symb x=inr a -> succ x=[]).
   apply nodes_in in X. destruct X as [i [I [[z [Z [K <-]]]|[z [Z <-]]]]];
    unfold symb,succ;cbn [c standard copy extra];rewrite dec_enc;intro T.
   + rewrite (leaf (well D) _ Z T);reflexivity.
   + rewrite (plan_leaf S z I Z T);reflexivity.
Qed.
Definition output_named : named.
Proof.
 refine (@Named result nameof result_ok _).
 intros x y [_ X] [_ Y] H.
 destruct (amount_pos x X) as [a [A K]],(amount_pos y Y) as [b [B J]].
 rewrite H,B in A. inversion A;subst;congruence.
Defined.
Lemma output_renders : renders f D output_named c.
Proof.
 constructor.
 - apply lookup.
 - apply (plan_used S).
 - intros i x I X T. change (In (copy c i x) nodes /\ symb (copy c i x)=label D x /\
                      succ (copy c i x)=map (route f D c i) (args D x)).
   split;[apply nodes_in;exists i;split;auto;left;exists x;auto|].
   unfold symb,succ;cbn [c standard copy];rewrite dec_enc;split;reflexivity.
 - intros i z I Z. change (In (extra c i z) nodes /\ symb (extra c i z)=mark f i z /\
     succ (extra c i z)=map (locate c i) (successors f i z) /\
     forall a,In a (successors f i z) -> valid_address f D i a).
   split;[apply nodes_in;exists i;split;auto;right;exists z;auto|].
   split;[unfold symb;cbn [c standard extra];now rewrite dec_enc|].
   split;[unfold succ;cbn [c standard extra];now rewrite dec_enc|].
   intros;eapply plan_edge;eauto.
 - intros;apply nodes_in;auto.
 - intros x [X T]. exact (amount_pos _ T).
 - intros n a k H. destruct (plan_root S n H) as [V P].
   destruct (recorded n H) as [R W]. split;auto. split;[split|split;assumption].
   + apply located;auto. apply nonempty.
   + change (0<amount (locate c 0 a));lia.
Qed.
End Build.
Theorem plan_drawn f D (A:sound_plan f D) : exists P,drawn f D P.
Proof.
 destruct (finite_out A) as [out O]. destruct (finite_reg A) as [l L].
 eexists. exists (standard D). split;[exact (@output_renders f D out l A O L)|].
 split;[apply faithful|apply (plan_limit A)].
Qed.
Theorem plan_available f D (A:sound_plan f D) : available f D.
Proof. intros E F. exact (plan_drawn (transfer_sound A F)). Qed.

Section ReadBack.
Context {f:plan} {D P:named} {c:chart}
 (R:renders f D P c) (B:embeds f D c).
Lemma collect l : incl l (verts P) -> exists out:nat->list nat,
 forall i z,i<count f -> (outside f i z /\ In (extra c i z) l <-> In z (out i)).
Proof.
 induction l as [|u l IH];intro A.
 - exists (fun _=>[]). simpl;tauto.
 - destruct (IH ltac:(intros y Y;apply A;right;auto)) as [out O].
   destruct (exhaustive R u (A _ (or_introl eq_refl))) as [j [J [[x [X [K H]]]|[y [Y H]]]]].
   + exists out. intros i z I. rewrite <- (O i z I). simpl. split;[|tauto].
     intros [Z [E|L]];[|auto].
     pose proof (@B j i (inl x) (inr z) (conj J (conj X K)) (conj I Z)
         (eq_trans H E)) as [_ T]. discriminate.
   + exists (fun i=>if Nat.eq_dec i j then y::out i else out i).
     intros i z I. simpl. split.
     * intros [Z [E|L]].
       -- destruct (@B j i (inr y) (inr z) (conj J Y) (conj I Z)
           (eq_trans H E)) as [<- T]. inversion T;subst.
          destruct Nat.eq_dec;[left;auto|congruence].
       -- assert (In z (out i)) by (apply (O _ _ I);auto).
          destruct Nat.eq_dec;[right;auto|auto].
     * destruct (Nat.eq_dec i j) as [->|N].
       -- intros [<-|L];[auto|]. apply (O _ _ I) in L;tauto.
       -- intro L. apply (O _ _ I) in L;tauto.
Qed.
Lemma outside_finite : exists out:nat->list nat,
 forall i z,i<count f -> (outside f i z <-> In z (out i)).
Proof.
 destruct (collect (incl_refl (verts P))) as [out O].
 exists out;intros i z I. rewrite <- (O _ _ I). split;[intro Z;split;[auto|exact (proj1 (outside_data R z I Z))]|tauto].
Qed.
End ReadBack.
Theorem plan_sound f D P (A:drawn f D P) : sound_plan f D.
Proof.
 destruct A as [c [R [B T]]]. constructor.
 - exact (outside_finite R B).
 - exists (map (name P) (verts P)). intros n a k N.
   destruct (root_in R n N) as [_ [[X _] [Y _]]].
   rewrite <-Y. apply in_map;auto.
 - exact (used R).
 - intros i z a I Z. exact (proj2 (proj2 (proj2 (outside_data R z I Z))) a).
 - intros i z a I Z L.
   destruct (outside_data R z I Z) as [X [U [Y _]]].
   rewrite L in U. rewrite (leaf (well P) _ X U) in Y.
   destruct (successors f i z);auto;discriminate.
 - intros n a k N. destruct (root_in R n N) as [Y [[_ P0] [_ T0]]];split;auto;lia.
 - intros n m a k j N M. destruct (root_in R n N) as [_ [_ [U _]]].
   destruct (root_in R m M) as [_ [_ [V _]]];congruence.
 - exact T.
Qed.

Definition list_roots (D:named) n :=
 if in_dec Nat.eq_dec n (map (name D) (support D))
 then Some (inl n:address,roots D (seek D n)) else None.
Lemma at_root (D:named) x (X:rooted D x) :
 list_roots D (name D x)=Some (inl (name D x),roots D x).
Proof.
 unfold list_roots;destruct in_dec;[now rewrite (lookup _ X)|exfalso;apply n,in_map,support_ok;auto].
Qed.
Lemma lists_root (D:named) n a k (Z:list_roots D n=Some (a,k)) :
 exists x, rooted D x /\ name D x=n /\ a=inl n /\ roots D x=k.
Proof.
 unfold list_roots in Z. destruct in_dec as [I|N];[|discriminate].
 apply in_map_iff in I;destruct I as [x [<- X]];apply support_ok in X.
 rewrite (lookup _ X) in Z;inversion Z;exists x;auto.
Qed.
Definition identity_plan (D:named) : plan :=
 {| count:=1;nonempty:=Nat.lt_0_succ 0;remove_label:=fun _=>false;
    outside:=fun _ _=>False; mark:=fun _ _=>inl 0;successors:=fun _ _=>[];
    redirect:=fun _ _=>inl 0;register:=list_roots D |}.
Definition identity_chart (D:named) : chart :=
 {| copy:=fun _ x=>x;extra:=fun _ x=>x;owner:=seek D |}.
Lemma identity_route D E i l :
 map (route (identity_plan D) E (identity_chart E) i) l=l.
Proof.
 rewrite (map_ext (route (identity_plan D) E (identity_chart E) i) (fun x=>x));
 [apply map_id|]. intros x;unfold route;destruct (label E x);reflexivity.
Qed.
Lemma identity_render D E (F:face D E) :
 renders (identity_plan D) E E (identity_chart E).
Proof.
 constructor.
 - apply lookup.
 - intros;discriminate.
 - intros i x I X K. rewrite identity_route. auto.
 - intros i z I Z. contradiction.
 - intros u U. exists 0;split;[apply nonempty|]. left. exists u;split;auto.
   split;[destruct (label E u);reflexivity|reflexivity].
 - intros u U. destruct (proj2 (proj1 F) _ U) as [x [X [_ [N M]]]].
   exists (inl (name E u));split.
   + cbn [register identity_plan]. rewrite <- N,<- M. apply at_root;auto.
   + apply lookup;auto.
 - intros n a k H. destruct (@lists_root D n a k H) as [x [X [<- [-> <-]]]].
   destruct (proj1 (proj1 F) _ X) as [y [_ [Y [N M]]]].
   rewrite N,M. cbn [locate owner identity_chart copy]. rewrite (lookup _ Y).
   split;[exists y;split;auto;split;[auto|destruct (label E y);reflexivity]|auto].
Qed.
Lemma identity_drawing D E (F:face D E) : drawn (identity_plan D) E E.
Proof.
 exists (identity_chart E). split;[exact (identity_render F)|]. split.
 - intros i j a b [I X] [J Y] T. split;[change (i<1) in I;change (j<1) in J;lia|].
   destruct a,b;try contradiction;f_equal;exact T.
 - intros n i k H. destruct (@lists_root D n (inl i) k H) as [x [X [N [A M]]]].
   destruct (proj1 (proj1 F) _ X) as [y [_ [Y [U V]]]].
   exists y;split;auto;split;[congruence|lia].
Qed.
Lemma identity_support D : supported (identity_plan D) D.
Proof. intros x X T. left;exists (name D x);apply at_root;auto. Qed.
Theorem identity_frame D : exists f, supported f D /\ drawn f D D.
Proof. exists (identity_plan D);split;[apply identity_support|apply identity_drawing,face_self]. Qed.
Theorem identity_pair D E : face D E -> exists f,supported f D /\ drawn f D D /\ drawn f E E.
Proof.
 intro F;exists (identity_plan D);split;[apply identity_support|].
 split;apply identity_drawing;auto using face_self.
Qed.
