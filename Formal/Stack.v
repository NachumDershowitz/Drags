(* Composition of a family of choices with an outer list of frames. *)
From Coq Require Import List Arith Bool Lia.
Require Import Sharing Indexed RootMaps Interface Frames Single Draw.
Import ListNotations.
Set Implicit Arguments.
Definition old (z:nat) := 2*z.
Definition new (z:nat) := 2*z+1.
Definition unpack (y:nat) : address :=
 if Nat.even y then inl (y/2) else inr (y/2).
Lemma even_l x : unpack (old x)=inl x.
Proof.
 unfold unpack,old. rewrite Nat.even_mul. simpl Nat.even.
 replace (2*x/2) with x;[reflexivity|apply Nat.div_unique with (r:=0);lia].
Qed.
Lemma odd_r x : unpack (new x)=inr x.
Proof.
 unfold unpack,new. rewrite Nat.even_add,Nat.even_mul. simpl Nat.even.
 replace ((2*x+1)/2) with x;[reflexivity|apply Nat.div_unique with (r:=1);lia].
Qed.
Definition tag (l:nat+nat) : option nat := match l with inl _=>None|inr a=>Some a end.
Definition labels (D:named) (L:nat->option nat) :=
 forall x,rooted D x -> L (name D x)=tag (label D x).
Lemma tags D E (F:face D E) : exists L,labels D L /\ labels E L.
Proof.
 exists (fun n=>tag (label D (seek D n))). split.
 - intros x X;now rewrite lookup.
 - intros y Y. destruct (proj2 (proj1 F) _ Y) as [x M].
   rewrite <-(proj1 (proj2 (proj2 M))),(lookup _ (proj1 M)).
   pose proof (proj2 (proj2 (proj2 F)) _ _ M) as H.
   destruct (label D x) as [a|a],(label E y) as [b|b];auto.
   + specialize (H b);intuition discriminate.
   + specialize (H a);intuition discriminate.
   + specialize (H a). pose proof (proj1 H eq_refl);congruence.
Qed.
Definition lift1 (a:address) : address :=
 match a with inl n=>inl n|inr z=>inr (old z) end.
Definition slot f n :=
 match register f n with Some (a,_)=>a | None=>inl 0 end.
Definition lift2 f (a:address) : address :=
 match a with inl n=>lift1 (slot f n)|inr z=>inr (new z) end.
Definition kind f L i (a:address) :=
 match a with inl n=>L n|inr z=>tag (mark f i z) end.
Definition cut (g:plan) l := match l with Some a=>remove_label g a|None=>false end.
Definition reroute f g L i j a :=
 match kind f L i a with
 | Some b=>if remove_label g b then lift2 f (redirect g j b) else lift1 a
 | None=>lift1 a end.
Definition redir f g L i j b :=
 if remove_label f b then reroute f g L i j (redirect f i b)
 else lift2 f (redirect g j b).
Definition extpred f g i j z :=
 match unpack z with
 | inl u=> outside f i u /\ retained g (mark f i u)=true
 | inr u=> outside g j u end.
Definition extmark f g i j z :=
 match unpack z with inl u=>mark f i u | inr u=>mark g j u end.
Definition extsucc f g L i j z :=
 match unpack z with
 | inl u=>map (reroute f g L i j) (successors f i u)
 | inr u=>map (lift2 f) (successors g j u) end.
Definition row f k := k mod count f.
Definition col f k := k / count f.
Definition total f g := count f * count g.
Lemma size f g : 0<total f g.
Proof. apply Nat.mul_pos_pos;apply nonempty. Qed.
Definition stack f g L := @Build_plan (total f g) (size f g)
 (fun b=>remove_label f b || remove_label g b)
 (fun k=>extpred f g (row f k) (col f k))
 (fun k=>extmark f g (row f k) (col f k))
 (fun k=>extsucc f g L (row f k) (col f k))
 (fun k=>redir f g L (row f k) (col f k))
 (fun n=>option_map (fun p=>(lift2 f (fst p),snd p)) (register g n)).
Lemma indices f g k : k<total f g -> row f k<count f /\ col f k<count g.
Proof.
 unfold total,row,col. pose proof (nonempty f).
 intro K. split;[apply Nat.mod_upper_bound;lia|apply Nat.Div0.div_lt_upper_bound;lia].
Qed.
Lemma zip f g i j : i<count f -> j<count g ->
 exists k,k<total f g /\ row f k=i /\ col f k=j.
Proof.
 intros I J. exists (i+j*count f). unfold total,row,col.
 split;[nia|]. rewrite Nat.Div0.mod_add,Nat.mod_small,Nat.div_add,Nat.div_small;auto;lia.
Qed.
Lemma row0 f : row f 0=0.
Proof. apply Nat.Div0.mod_0_l. Qed.
Lemma col0 f : col f 0=0.
Proof. apply Nat.Div0.div_0_l. Qed.
Lemma retained_both f g L l :
 retained (stack f g L) l = retained f l && retained g l.
Proof. destruct l;simpl;auto. apply negb_orb. Qed.
Lemma retained_tag g l : retained g l=negb (cut g (tag l)).
Proof. destruct l;reflexivity. Qed.

Definition node f D i (u:address) :=
 match u with
 | inl x=> live D x /\ retained f (label D x)=true
 | inr z=>outside f i z end.
Definition atnode f D i (u:address) :=
 match u with inl x=>label D x|inr z=>mark f i z end.
Definition place c i (u:address) :=
 match u with inl x=>copy c i x |inr z=>extra c i z end.
Definition addr (D:named) (a:address) : address :=
 match a with inl n=>inl (seek D n)|inr z=>inr z end.
Definition follow f (D:named) i x :=
 match label D x with
 | inl _=>inl x
 | inr b=>if remove_label f b then addr D (redirect f i b) else inl x end.
Definition edges f (D:named) i (u:address) :=
 match u with inl x=>map (follow f D i) (args D x)
 | inr z=>map (addr D) (successors f i z) end.
Lemma point f D i a (V:valid_address f D i a) : node f D i (addr D a).
Proof.
 destruct a as [n|z];[|exact V]. destruct V as [x [[X R] [<- K]]].
 simpl. rewrite lookup;[auto|split;auto].
Qed.
Lemma location f D P c i a (R:renders f D P c) (V:valid_address f D i a) :
 locate c i a=place c i (addr D a).
Proof.
 destruct a as [n|z];auto. destruct V as [x [X [<- K]]]. simpl.
 now rewrite (owner_ok R X),lookup.
Qed.
Lemma on_arg D x y : live D x -> In y (args D x) -> incoming D y.
Proof. intros X Y;apply in_flat_map;exists x;auto. Qed.
Lemma read_node f D P c i u (R:renders f D P c) (I:i<count f) (V:node f D i u) :
 live P (place c i u) /\ label P (place c i u)=atnode f D i u /\
 args P (place c i u)=map (place c i) (edges f D i u).
Proof.
 destruct u as [x|z].
 - destruct V as [X K]. destruct (inside_data R x I X K) as [H [T B]].
   split;[exact H|]. split;[exact T|]. simpl. rewrite B,map_map.
   apply map_ext_in. intros y Y. unfold route,follow.
   destruct (label D y) as [b|b] eqn:L;auto. destruct (remove_label f b) eqn:J;auto.
   apply (location _ _ R). apply (used R);auto. exists y;split;auto;exact (on_arg _ _ _ X Y).
 - destruct (outside_data R z I V) as [H [T [B A]]].
   split;[exact H|]. split;[exact T|]. simpl. rewrite B,map_map.
   apply map_ext_in. intros a Y. apply (location _ _ R);auto.
Qed.
Lemma all_nodes f D P c (R:renders f D P c) x (X:live P x) :
 exists i u, i<count f /\ node f D i u /\ place c i u=x.
Proof.
 destruct (exhaustive R x X) as [i [I [[y [Y [K J]]]|[z [Z J]]]]].
 - exists i,(inl y);simpl;auto.
 - exists i,(inr z);simpl;auto.
Qed.
Lemma read_edge f D P c i u v (R:renders f D P c) (I:i<count f)
 (V:node f D i u) (E:In v (edges f D i u)) : node f D i v.
Proof.
 destruct u as [x|z].
 - destruct V as [X K]. apply in_map_iff in E. destruct E as [y [<- Y]].
   pose proof (closed_args (well D) _ _ X Y) as Z.
   unfold follow. destruct (label D y) as [a|a] eqn:L.
   + simpl;rewrite L;auto.
   + destruct (remove_label f a) eqn:J.
     * apply point. apply (used R);auto. exists y;split;auto;exact (on_arg _ _ _ X Y).
     * simpl;rewrite L;simpl;rewrite J;auto.
 - apply in_map_iff in E. destruct E as [a [<- Y]].
   apply point. apply (proj2 (proj2 (proj2 (outside_data R z I V))));auto.
Qed.

Definition family_draw f D P :=
 forall i,i<count f -> exists U,drawn (single f i) D U /\ indexed P U.
Lemma fresh_old a b : lift1 a=lift1 b -> a=b.
Proof. destruct a,b;simpl;intro E;inversion E;f_equal;unfold old in *;lia. Qed.
Lemma diff a z : lift1 a<>inr (new z).
Proof. destruct a;simpl;intro E;inversion E;unfold new,old in *;lia. Qed.
Lemma classify z : match unpack z with inl y=>z=old y|inr y=>z=new y end.
Proof.
 unfold unpack. destruct (Nat.even z) eqn:E.
 - apply Nat.even_spec in E. destruct E as [y ->]. unfold old. rewrite Nat.mul_comm,Nat.div_mul;lia.
 - apply Nat.negb_even in E || idtac.
   assert (A:Nat.odd z=true) by (rewrite <-Nat.negb_even,E;auto).
   apply Nat.odd_spec in A. destruct A as [y ->]. unfold new.
   replace ((2*y+1)/2) with y;[reflexivity|apply Nat.div_unique with (r:=1);lia].
Qed.
Definition local_draw f D i U c := renders (single f i) D U c.
Lemma local_node f D i U c (R:local_draw f D i U c) u (B:node f D i u) :
 live U (place c 0 u) /\ label U (place c 0 u)=atnode f D i u /\
 args U (place c 0 u)=map (place c 0) (edges f D i u).
Proof. exact (@read_node (single f i) D U c 0 u R (Nat.lt_0_succ 0) B). Qed.
Lemma local_all f D i U c (R:local_draw f D i U c) x (X:live U x) :
 exists u,node f D i u /\ place c 0 u=x.
Proof.
 destruct (all_nodes R x X) as [j [u [J [A B]]]]. simpl in J.
 assert (j=0) by lia. subst. exists u;split;auto.
Qed.
Lemma local_root f D i U c (R:local_draw f D i U c) x (X:rooted U x) :
 register f (name U x)=Some (slot f (name U x),roots U x) /\
 valid_address f D i (slot f (name U x)) /\
 place c 0 (addr D (slot f (name U x)))=x.
Proof.
 destruct (root_out R X) as [a [H T]].
 pose proof (proj1 (root_in R _ H)) as V.
 cbn [single register] in H. unfold slot;rewrite H.
 rewrite <-(@location (single f i) D U c 0 a R V). auto.
Qed.
Lemma label_at f D L i a (A:labels D L) (V:valid_address f D i a) :
 kind f L i a=tag (atnode f D i (addr D a)).
Proof. destruct a;auto. destruct V as [x [X [<- _]]]. simpl;rewrite lookup;auto. Qed.
Lemma lift1_ok f g L D k a (V:valid_address f D (row f k) a)
 (T:cut g (kind f L (row f k) a)=false) (A:labels D L) :
 valid_address (stack f g L) D k (lift1 a).
Proof.
 destruct a as [n|z].
 - destruct V as [x [X [<- K]]]. exists x;split;auto. split;auto.
   rewrite retained_both,K,retained_tag. simpl in T. rewrite (A _ X) in T;rewrite T;auto.
 - change (extpred f g (row f k) (col f k) (old z)). unfold extpred;rewrite even_l;split;auto.
   rewrite retained_tag. simpl in T;rewrite T;auto.
Qed.
Lemma lift2_ok f g L D k i j U c a (I:row f k=i) (J:col f k=j)
 (R:local_draw f D i U c) (V:valid_address g U j a) (A:labels D L) :
 valid_address (stack f g L) D k (lift2 f a).
Proof.
 subst. destruct a as [n|z].
 - destruct V as [x [X [<- K]]]. destruct (local_root R X) as [_ [B H]].
   apply lift1_ok;auto. rewrite (label_at f _ _ A B),<-(proj1 (proj2 (local_node R _ (point f _ _ _ B)))),H.
   rewrite retained_tag in K. now apply negb_true_iff.
 - unfold lift2. change (extpred f g (row f k) (col f k) (new z)).
   unfold extpred. now rewrite odd_r.
Qed.

Definition pointed_at f D i a :=
 (exists z, outside f i z /\ In a (successors f i z)) \/
 (exists b, remove_label f b=true /\ positive D b /\ redirect f i b=a).
Lemma outside_internal f D i U c (R:local_draw f D i U c)
 z a (Z:outside f i z) (I:In a (successors f i z)) :
 exists b,mark f i z=inl b.
Proof.
 destruct (mark f i z) eqn:E;[eauto|].
 pose proof (@outside_data _ _ _ _ R 0 z (Nat.lt_0_succ 0) Z) as [X [Y [W _]]].
 cbn [single mark successors] in *. rewrite E in Y.
 rewrite (leaf (well U) _ X Y) in W. destruct (successors f i z);[contradiction|discriminate].
Qed.
Lemma incident f D i U c (R:local_draw f D i U c) a (T:pointed_at f D i a) :
 valid_address f D i a /\ incoming U (place c 0 (addr D a)).
Proof.
 destruct T as [[z [Z H]]|[b [B [[x [X L]] <-]]]].
 - destruct (@outside_data _ _ _ _ R 0 z (Nat.lt_0_succ 0) Z) as [Y [_ [_ M]]].
   split;[apply M;auto|]. apply (on_arg _ _ _ Y).
   change (In (place c 0 (addr D a)) (args U (place c 0 (inr z)))). rewrite (proj2 (proj2 (local_node R (inr z) Z))). apply in_map,in_map;exact H.
 - split.
   + exact (@used _ _ _ _ R 0 b (Nat.lt_0_succ 0) (ex_intro _ x (conj X L)) B).
   + apply in_flat_map in X. destruct X as [p [P X]]. change (In x (args D p)) in X.
     assert (K:retained f (label D p)=true).
     { destruct (label D p) eqn:E;auto. rewrite (leaf (well D) _ P E) in X;contradiction. }
     destruct (local_node R (inl p) (conj P K)) as [Y [_ W]].
     apply (on_arg _ _ _ Y). rewrite W. apply in_map. apply in_map_iff.
     exists x;split;auto. unfold follow;rewrite L,B;auto.
Qed.
Definition direct f D b := positive D b /\ remove_label f b=false.
Lemma pos_direct f D i U c (R:local_draw f D i U c) a (T:direct f D a) : positive U a.
Proof.
 destruct T as [[x [X L]] B]. pose proof (incoming_live (well D) x X) as Y.
 apply in_flat_map in X. destruct X as [p [P X]]. change (In x (args D p)) in X.
 assert (K:retained f (label D p)=true).
 { destruct (label D p) eqn:E;auto. rewrite (leaf (well D) _ P E) in X;contradiction. }
 destruct (local_node R (inl p) (conj P K)) as [Z [_ W]].
 exists (copy c 0 x). split.
 - apply (on_arg _ _ _ Z). rewrite W. apply in_map_iff. exists (inl x);split;auto.
   apply in_map_iff. exists x;split;auto. unfold follow;rewrite L,B;auto.
 - assert (Kx:node f D i (inl x)) by (simpl;rewrite L;simpl;rewrite B;auto).
   exact (eq_trans (proj1 (proj2 (local_node R _ Kx))) L).
Qed.

Lemma trace_in f D L i U c b (R:local_draw f D i U c) (A:labels D L) :
 positive U b -> direct f D b \/ exists a,pointed_at f D i a /\ kind f L i a=Some b.
Proof.
 intros [x [X H]]. apply in_flat_map in X. destruct X as [p [P X]].
 destruct (local_all R p P) as [u [B <-]].
 change (In x (args U (place c 0 u))) in X.
 rewrite (proj2 (proj2 (local_node R u B))) in X. apply in_map_iff in X.
 destruct X as [v [<- W]].
 assert (T:forall a,v=addr D a -> pointed_at f D i a ->
    exists a,pointed_at f D i a /\ kind f L i a=Some b).
 { intros a E M. exists a;split;auto. subst v.
   destruct (incident R M) as [V _].
   rewrite (label_at f _ _ A V),<-(proj1 (proj2 (local_node R _ (point f _ _ _ V)))),H;auto. }
 destruct u as [p|z];apply in_map_iff in W.
 - destruct W as [y [<- Y]]. destruct B as [P' _].
   pose proof (on_arg _ _ _ P' Y) as J.
   pose proof (closed_args (well D) _ _ P' Y) as Y'.
   unfold follow in *. destruct (label D y) as [a|a] eqn:F.
   + assert (K:node f D i (inl y)) by (simpl;rewrite F;auto).
     rewrite (proj1 (proj2 (local_node R _ K))) in H. simpl in H;congruence.
   + destruct (remove_label f a) eqn:C.
     * right. apply (T _ eq_refl). right;exists a;split;auto. split;auto. exists y;auto.
     * assert (K:node f D i (inl y)) by (simpl;rewrite F;simpl;rewrite C;auto).
       rewrite (proj1 (proj2 (local_node R _ K))) in H. simpl in H.
       assert (a=b) by congruence. subst. left;split;auto;exists y;auto.
 - destruct W as [a [<- Y]]. right. apply (T _ eq_refl). left;exists z;auto.
Qed.
