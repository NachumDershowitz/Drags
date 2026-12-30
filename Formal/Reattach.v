(* Reattach the outside of a cut along a direct link. *)
From Coq Require Import List Arith Lia Bool Permutation.
Require Import Sharing Indexed Interface RootMaps Frames Draw.
Require Fresh.
Import ListNotations.
Set Implicit Arguments.
Definition adec : forall a b:address,{a=b}+{a<>b}.
Proof. decide equality;apply Nat.eq_dec. Defined.
Definition slots (f:plan) zs := flat_map (successors f 0) zs.
Definition debit (f:plan) zs n := count_occ adec (slots f zs) (inl n).
Definition retains (f:plan) a k :=
 (k=0 /\ forall n j, register f n<>Some (a,j)) \/
 exists n, register f n=Some (a,k).
Definition budget (f:plan) (D:named) zs :=
 forall x, rooted D x -> exists k, retains f (inl (name D x)) k /\
     roots D x = debit f zs (name D x) + k.
Definition demand G a :=
 length (filter (fun x=>if tag_eq (label G x) (inr a) then true else false) (Wiring.heads G)).
Definition unrooted (f:plan) (D:named) :=
 forall x, rooted D x -> retained f (label D x)=true.
Definition binds_out (f:plan) (D:named) :=
 forall a,occurs D a -> remove_label f a=true ->
 exists z,redirect f 0 a=inr z /\ outside f 0 z.
Definition passive (f:plan) :=
 forall z a,outside f 0 z -> mark f 0 z=inr a -> remove_label f a=false.
Definition enumerates f zs :=
 NoDup zs /\ forall z, outside f 0 z <-> In z zs.
Definition uniform D E W V :=
 exists beta:nat->option nat,
 (forall x a, live D x -> label D x=inr a -> W x=beta a) /\
 (forall y a, live E y -> label E y=inr a -> V y=beta a).
Definition clear_context (forbidV forbidL:list nat) C (W:board) :=
 (forall x,live C x -> ~ In x forbidV) /\
 (forall x a y,live C x -> label C x=inr a -> W x=Some y -> ~ In a forbidL).

Lemma same_ports f D E i a (A:aligned D E) (U:unrooted f E) :
 valid_address f D i a -> valid_address f E i a.
Proof.
 destruct a as [n|z];[|auto]. intros [x [X [<- _]]].
 destruct (proj1 A x X) as [y [_ [Y [N M]]]]. exists y. auto.
Qed.
Lemma cut_transfer f (D E:named) (F:count f=1) (S:sound_plan f D)
 (A:aligned D E) (U:unrooted f E) (B:binds_out f E) : sound_plan f E.
Proof.
 destruct S as [O G C H L R J T]. constructor;auto.
 - intros i a I [x [X M]] K. assert (i=0) by lia. subst i.
   destruct (B a (ex_intro _ x (conj (incoming_live (well E) x X) M)) K) as [z [Z Y]].
   rewrite Z;auto.
 - intros. eapply same_ports;eauto.
 - intros n a k X. destruct (R _ _ _ X);split;auto. eapply same_ports;eauto.
 - intros n i k V. destruct (T _ _ _ V) as [x [X [N J']]].
   destruct (proj1 A x X) as [y [_ [Y [M P]]]]. exists y. split;auto;split;congruence || lia.
Qed.
Lemma budget_transfer f (D E:named) zs (A:aligned D E) (B:budget f D zs) : budget f E zs.
Proof.
 intros y Y. destruct (proj2 A _ Y) as [x [X [_ [N P]]]]. rewrite <-N,<-P;auto.
Qed.

(* The common outside vertices need the same initial number of roots.
   Every edge head is counted separately, allowing repeated arguments. *)
Definition variables f G x :=
 match label G x with inr a=>if remove_label f a then [a] else [] | _=>[] end.
Definition demands f G := flat_map (variables f G) (Wiring.heads G).
Definition sent f z a := if adec (redirect f 0 a) (inr z) then true else false.
Definition incoming_amount f G z := length (filter (sent f z) (demands f G)).
Lemma demands_count f G a : count_occ Nat.eq_dec (demands f G) a=
 if remove_label f a then demand G a else 0.
Proof.
 unfold demand,demands. induction (Wiring.heads G) as [|x l IH].
 - destruct (remove_label f a);reflexivity.
 - cbn [flat_map filter]. unfold variables at 1.
   destruct (label G x) as [b|b];destruct tag_eq as [H|H];try discriminate.
   + exact IH.
   + inversion H;subst b. destruct (remove_label f a) eqn:R;simpl in *.
     * destruct (Nat.eq_dec a a);congruence.
     * auto.
   + destruct (remove_label f b) eqn:K;simpl;auto. destruct (Nat.eq_dec b a);congruence.
Qed.
Lemma same_amount f D E z (M:forall a,remove_label f a=true -> demand D a=demand E a) :
 incoming_amount f D z=incoming_amount f E z.
Proof.
 assert (P:Permutation (demands f D) (demands f E)).
 { apply (proj2 (Permutation_count_occ Nat.eq_dec _ _));intro a.
   rewrite !demands_count. destruct (remove_label f a) eqn:R;auto. }
 unfold incoming_amount. remember (demands f D) as d. remember (demands f E) as e.
 clear Heqd Heqe. induction P;simpl;auto.
 - destruct (sent f z x);simpl;congruence.
 - destruct (sent f z x),(sent f z y);simpl;auto.
 - congruence.
Qed.

(* Decode the root register by address. *)
Definition entries f r := forall n a k,register f n=Some (a,k) -> In n r.
Definition at_address f a n :=
 match register f n with
 | Some (b,_)=>if adec b a then true else false
 | None=>false end.
Definition who f r a := match find (at_address f a) r with Some n=>n | None=>0 end.
Definition remains f r a :=
 match register f (who f r a) with
 | Some (b,k)=>if adec b a then k else 0
 | None=>0 end.
Lemma recorded_at f D r n a k (S:sound_plan f D) (R:entries f r)
 (J:register f n=Some (a,k)) : who f r a=n /\ remains f r a=k.
Proof.
 assert (K:who f r a=n).
 { unfold who. destruct (find _ _) as [m|] eqn:F.
   - apply find_some in F as [_ V]. unfold at_address in V.
     destruct (register f m) as [[b j]|] eqn:T;[|discriminate].
     destruct (adec b a);[subst;exact (plan_inj S m n T J)|discriminate].
   - pose proof (find_none _ _ F n (R _ _ _ J)) as L.
     unfold at_address in L. rewrite J in L;destruct (adec a a);congruence. }
 split;auto. unfold remains;rewrite K,J. destruct adec;congruence.
Qed.
Lemma address_pos f r a (H:0<remains f r a) :
 register f (who f r a)=Some (a,remains f r a).
Proof.
 unfold remains in H|-*. destruct (register _ _) as [[b k]|];[|lia].
 destruct (adec b a);[congruence|lia].
Qed.
Lemma retained_amount f D r a k (S:sound_plan f D) (R:entries f r)
 (K:retains f a k) : remains f r a=k.
Proof.
 destruct K as [[-> N]|[n T]].
 - destruct (Nat.eq_dec (remains f r a) 0);auto.
   exfalso;apply (N (who f r a) (remains f r a));apply address_pos;lia.
 - exact (proj2 (recorded_at n S R T)).
Qed.

Definition key t a := t+tag a.
Definition token t x := untag (x-t).
Lemma decode_key t a : token t (key t a)=a.
Proof. unfold token,key. replace (t+tag a-t) with (tag a) by lia. apply untag_tag. Qed.
Lemma unique_key t a b : key t a=key t b -> a=b.
Proof. intro K. now rewrite <-(decode_key t a),K,decode_key. Qed.
Definition input_slots f zs := nodup adec
 (filter (fun a:address=>match a with inl _=>true|_=>false end) (slots f zs)).
Definition keys f zs := input_slots f zs ++ map (@inr nat nat) zs.
Lemma key_set f zs a : In a (keys f zs) <->
 match a with inl n=>In (inl n) (slots f zs) | inr z=>In z zs end.
Proof.
 unfold keys,input_slots. rewrite in_app_iff,nodup_In,filter_In,in_map_iff.
 destruct a;simpl.
 - split;[intros [[B _]|[x [E _]]];[auto|discriminate]|auto].
 - split;[intros [[_ E]|[x [E A]]];[discriminate|congruence]|eauto].
Qed.
Lemma keys_nd f zs (Z:NoDup zs) : NoDup (keys f zs).
Proof.
 unfold keys. apply NoDup_app.
 - apply NoDup_nodup.
 - induction Z;[constructor|]. simpl. constructor;auto.
   intro X;apply in_map_iff in X as [y [P A]];congruence.
 - intros a A B. unfold input_slots in A;rewrite nodup_In,filter_In in A.
   apply in_map_iff in B as [z [<- B]]. discriminate (proj2 A).
Qed.
Lemma keys_unique f zs t (Z:NoDup zs) : NoDup (map (key t) (keys f zs)).
Proof.
 pose proof (keys_nd f Z). induction H;simpl;constructor;auto.
 intro I;apply in_map_iff in I as [y [T Y]]. apply unique_key in T;congruence.
Qed.
Definition stamp (l:nat+nat) := match l with inl _=>0 | inr a=>a end.
Definition fresh_for (D:named) f zs t :=
 (forall x,live D x -> x<t) /\
 (forall x a, live D x -> label D x=inr a -> a<t) /\
 (forall z a,In z zs -> mark f 0 z=inr a -> a<t).
Definition fresh_list D f zs := verts D ++ map (fun x=>stamp (label D x)) (verts D) ++
                                              map (fun z=>stamp (mark f 0 z)) zs.
Lemma fresh_list_ok (D:named) f zs t (B:forall u,In u (fresh_list D f zs) -> u<t) :
 fresh_for D f zs t.
Proof.
 split;[intros;apply B,in_or_app;auto|]. split;intros x a X L;apply B,in_or_app;right;apply in_or_app.
 - left. apply in_map_iff. exists x;rewrite L;auto.
 - right. apply in_map_iff. exists x;rewrite L;auto.
Qed.

Definition payload f G r (a:address) := match a with
 | inl _=>0 | inr z=>remains f r (inr z)+incoming_amount f G z end.
Definition cmark f t a := match a with
 | inl n=>inr (t+n) | inr z=>mark f 0 z end.
Definition cargs f t (a:address) := match a with
 | inl _=>[] | inr z=>map (key t) (successors f 0 z) end.
Definition outside_graph f B zs t := Graph (map (key t) (keys f zs))
 (fun x=>cmark f t (token t x)) (fun x=>cargs f t (token t x))
 (fun x=>B (token t x)).
Lemma outside_heads f B zs t :
 Wiring.heads (outside_graph f B zs t) = map (key t) (slots f zs).
Proof.
 change (flat_map (fun x=>cargs f t (token t x))
           (map (key t) (input_slots f zs ++ map (@inr nat nat) zs))=map (key t) (slots f zs)).
 rewrite map_app,flat_map_app.
 assert (Z:flat_map (fun x=>cargs f t (token t x)) (map (key t) (input_slots f zs))=[]).
 { assert (N:forall a,In a (input_slots f zs) -> exists n,a=inl n).
   { intros [n|y] A;[eauto|]. unfold input_slots in A;rewrite nodup_In,filter_In in A;discriminate (proj2 A). }
   revert N. generalize (input_slots f zs) as l. intros l. induction l as [|a l I];auto.
   intro N. destruct (N a (or_introl eq_refl)) as [n ->].
   simpl map. cbn [flat_map]. rewrite decode_key. apply I;intros;apply N;right;auto. }
 rewrite Z. clear Z. simpl app. unfold slots. induction zs;simpl;auto.
 rewrite decode_key,map_app;cbn [cargs];rewrite IHzs;auto.
Qed.
Definition bind f t a :=
 if remove_label f a then Some (key t (redirect f 0 a)) else None.
Definition deploy f t (l:nat+nat) :=
 match l with inr a=>bind f t a | inl _=>None end.
Definition hook (D:named) (a:address) :=
 match a with inl n=>Some (seek D n) | inr _=>None end.
Definition wiring f (D:named) C t : board := fun x=>
 if in_dec Nat.eq_dec x (verts D) then deploy f t (label D x)
 else if in_dec Nat.eq_dec x (verts C) then hook D (token t x) else None.
Definition place D t (a:address) :=
 match a with inl n=>seek D n | inr z=>key t (inr z) end.

Section One.
Context {f:plan} {D:named} {zs r:list nat} {t:nat} {B:address->nat}.
Hypotheses (I:count f=1) (Z:enumerates f zs) (R:entries f r)
 (S:sound_plan f D) (U:unrooted f D) (T:binds_out f D)
 (L:passive f) (J:budget f D zs) (F:fresh_for D f zs t)
 (M:forall a,B a=payload f D r a).
Let C:=outside_graph f B zs t.
Let G:=Fresh.combine D C.
Let W:=wiring f D C t.
Lemma c_live a : live C (key t a) <-> In a (keys f zs).
Proof.
 change (In (key t a) (map (key t) (keys f zs)) <-> In a (keys f zs)). rewrite in_map_iff.
 split;[intros [b [E H]];apply unique_key in E;congruence|eauto].
Qed.
Lemma c_inv x : live C x -> exists a, In a (keys f zs) /\ key t a=x.
Proof.
 intro X. apply in_map_iff in X as [a [A H]]. exists a;auto.
Qed.
Lemma c_valid a : In a (slots f zs) -> valid_address f D 0 a.
Proof.
 intro H;apply in_flat_map in H as [z [Q K]]. exact (plan_edge S z a (nonempty _) (proj2 (proj2 Z z) Q) K).
Qed.
Lemma c_slot a : In a (slots f zs) -> In a (keys f zs).
Proof.
 intro H;rewrite key_set. destruct a;auto. apply (proj2 Z);apply (c_valid _ H).
Qed.
Lemma c_ok : graph_ok C.
Proof.
 constructor;[apply keys_unique;apply Z| |].
 - intros x y X A. destruct (c_inv _ X) as [a [Y <-]].
   change (In y (cargs f t (token t (key t a)))) in A.
   rewrite decode_key in A. destruct a as [n|z];[contradiction|].
   apply in_map_iff in A as [b [<- H]]. apply c_live,c_slot,in_flat_map.
   exists z;split;auto;apply key_set in Y;auto.
 - intros x a X H. destruct (c_inv _ X) as [b [Y <-]].
   change (cmark f t (token t (key t b))=inr a) in H.
   change (cargs f t (token t (key t b))=[]).
   rewrite decode_key in H|-*. destruct b as [n|z];[reflexivity|].
   apply key_set in Y. cbn [cargs]. rewrite (plan_leaf S z (nonempty _) (proj2 (proj2 Z z) Y) H);auto.
Qed.
Lemma apart x : live D x -> ~live C x.
Proof. intros X Y;destruct (c_inv _ Y) as [a [_ <-]]. specialize (proj1 F _ X). unfold key;lia. Qed.
Lemma g_ok : graph_ok G.
Proof. exact (proj1 (proj2 (Fresh.combined (well D) c_ok apart))). Qed.
Lemma juxtaposed : beside D C G.
Proof.
 split;[rewrite map_id;apply Permutation_refl|].
 split;intros x X;rewrite map_id;unfold G, Fresh.combine, label,roots,args;simpl.
 - rewrite !Fresh.own;auto.
 - rewrite !Fresh.other;auto;intro Y;exact (apart x Y X).
Qed.
Lemma w_input x (X:live D x) : W x=deploy f t (label D x).
Proof. unfold W,wiring. destruct in_dec;[auto|contradiction]. Qed.
Lemma w_out a (A:In a (keys f zs)) : W (key t a)=hook D a.
Proof.
 assert (Y:live C (key t a)) by (apply c_live;auto).
 unfold W,wiring. destruct in_dec as [U0|U0];[contradiction (apart _ U0 Y)|].
 destruct in_dec;[now rewrite decode_key|contradiction].
Qed.
Lemma in_target x y (X:live D x) (H:W x=Some y) :
 exists z, outside f 0 z /\ key t (inr z)=y.
Proof.
 rewrite (w_input _ X) in H. unfold deploy in H.
 destruct (label D x) as [b|a] eqn:A;[discriminate|]. unfold bind in H.
 destruct (remove_label f a) eqn:K;[|discriminate].
 destruct (@T a (ex_intro _ x (conj X A)) K) as [z [N Q]]. rewrite N in H.
 exists z;split;auto;congruence.
Qed.
Lemma outside_live z (Y:outside f 0 z) : live C (key t (inr z)).
Proof. rewrite c_live,key_set. apply (proj2 Z);auto. Qed.
Lemma out_live x y (X:live C x) (H:W x=Some y) : rooted D y.
Proof.
 destruct (c_inv _ X) as [a [A <-]]. rewrite (w_out _ A) in H.
 destruct a as [n|z];[|discriminate]. apply key_set in A.
 destruct (c_valid _ A) as [p [P [<- _]]]. simpl hook in H.
 rewrite (lookup _ P) in H;congruence.
Qed.
Lemma typed : Wiring.legal G W.
Proof.
 intros x y H. destruct (in_dec Nat.eq_dec x (verts D)) as [X|N].
 - destruct (in_target _ X H) as [z [Z0 <-]].
   destruct (part_left juxtaposed _ X) as [J0 M0].
   split;auto. split;[|exact (proj1 (part_right juxtaposed _ (outside_live _ Z0)))].
   rewrite (w_input _ X) in H. unfold Wiring.sprout.
   change (exists a,label G x=inr a). rewrite M0.
   destruct (label D x);[discriminate|eauto].
 - assert (X:live C x).
   { unfold W,wiring in H. destruct in_dec;[contradiction|].
     destruct in_dec;[auto|discriminate]. }
   destruct (part_right juxtaposed _ X) as [J0 M0]. split;auto. split.
   + destruct (c_inv _ X) as [a [A <-]]. rewrite (w_out _ A) in H.
     destruct a as [n|z];[|discriminate]. exists (t+n).
     change (label G (key t (inl n))=inr (t+n)). rewrite M0.
     change (cmark f t (token t (key t (inl n)))=inr (t+n)).
     rewrite decode_key;auto.
   + exact (proj1 (part_left juxtaposed _ (proj1 (out_live _ X H)))).
Qed.
Lemma fixed x (X:rooted D x) : W x=None.
Proof.
 rewrite (w_input _ (proj1 X)). pose proof (@U x X) as K.
 unfold deploy,bind;destruct (label D x);[auto|].
 simpl in K. destruct (remove_label f n);[discriminate|auto].
Qed.
Lemma flat x y (H:W x=Some y) : W y=None.
Proof.
 destruct (part_cases juxtaposed x (proj1 (typed x H))) as [X|X].
 - destruct (in_target _ X H) as [z [N <-]].
   rewrite w_out;[reflexivity|rewrite key_set;apply (proj2 Z);auto].
 - apply fixed. exact (out_live _ X H).
Qed.
Lemma depth x y : Wiring.reaches W x y -> W x=Some y.
Proof.
 intro H. destruct (Wiring.split_reach H) as [z [W0 K]].
 rewrite <- (Wiring.ge_stop (flat _ W0) K);auto.
Qed.
Lemma legal : Wiring.chain_ok G W.
Proof.
 split;[exact typed|]. intros x H. apply depth in H.
 pose proof (flat _ H);congruence.
Qed.
Lemma one_hop x y (H:W x=Some y) : resolve G W x=y.
Proof.
 unfold resolve. rewrite (Wiring.rho_step x legal H).
 apply Wiring.unchanged. exact (flat _ H).
Qed.
Lemma letter a (A:In a (keys f zs)) : label G (key t a)=cmark f t a.
Proof.
 rewrite (proj2 (part_right juxtaposed _ (proj2 (c_live _) A))).
 change (cmark f t (token t (key t a))=cmark f t a). now rewrite decode_key.
Qed.
Lemma labels_agree x y : live G x -> live G y -> label G x=label G y -> W x=W y.
Proof.
 intros X Y H. destruct (part_cases juxtaposed x X) as [P|P],
  (part_cases juxtaposed y Y) as [Q|Q].
 - rewrite (w_input _ P),(w_input _ Q). rewrite (proj2 (part_left juxtaposed _ P)),
    (proj2 (part_left juxtaposed _ Q)) in H;congruence.
 - destruct (c_inv _ Q) as [a [A <-]]. rewrite (w_out _ A),(w_input _ P).
   rewrite (letter _ A),(proj2 (part_left juxtaposed _ P)) in H.
   destruct a as [n|z].
   + assert (t+n<t) by (eapply (proj1 (proj2 F));eauto). lia.
   + rewrite H. apply key_set in A. simpl.
     destruct (mark f 0 z) as [b|b] eqn:K;[auto|].
     cbn [deploy];unfold bind. rewrite (@L z b (proj2 (proj2 Z z) A) K);auto.
 - destruct (c_inv _ P) as [a [A <-]]. rewrite (w_out _ A),(w_input _ Q).
   rewrite (letter _ A),(proj2 (part_left juxtaposed _ Q)) in H.
   destruct a as [n|z].
   + assert (t+n<t) by (eapply (proj1 (proj2 F));eauto). lia.
   + rewrite <- H. apply key_set in A. simpl.
     destruct (mark f 0 z) as [b|b] eqn:K;[auto|].
     cbn [deploy];unfold bind. rewrite (@L z b (proj2 (proj2 Z z) A) K);auto.
 - destruct (c_inv _ P) as [a [A <-]],(c_inv _ Q) as [b [N <-]].
   rewrite (letter _ A),(letter _ N) in H. rewrite (w_out _ A),(w_out _ N).
   apply key_set in A,N. destruct a as [n|z],b as [m|w];simpl in *.
   + injection H as E. assert (n=m) by lia. congruence.
   + assert (t+n<t) by (eapply (proj2 (proj2 F));eauto). lia.
   + assert (t+m<t) by (eapply (proj2 (proj2 F));eauto). lia.
   + reflexivity.
Qed.
Lemma coheres : coherent G W.
Proof.
 split.
 - intros x y X Y H. unfold keep,Wiring.keep;now rewrite (labels_agree _ _ X Y H).
 - intros x y X Y H K _. unfold keep,Wiring.keep in K.
   pose proof (labels_agree _ _ X Y H) as N.
   destruct (W x) as [u|] eqn:P;[|discriminate].
   rewrite (one_hop _ P),(one_hop _ (eq_sym N)).
   apply bisim_refl;[|apply Wiring.alive;split;
     [exact (proj2 (proj2 (typed _ P)))|exact (flat _ P)]].
   (* Coherence only uses chain legality. *)
   constructor;[apply NoDup_filter,once;exact g_ok| |].
   + intros a b L0 L1. apply output_live in L0.
     apply in_map_iff in L1 as [d [<- J0]]. apply Wiring.rho_in;[exact legal|].
     exact (closed_args g_ok _ _ (proj1 L0) J0).
   + intros a k L0 J0. apply output_live in L0.
     change (map (resolve G W) (args G a)=[]).
     now rewrite (leaf g_ok _ (proj1 L0) J0).
Qed.

Lemma edge_list : Wiring.heads G=Wiring.heads D++map (key t) (slots f zs).
Proof.
 rewrite <-(outside_heads f B zs t).
 change (flat_map (args G) (verts D++verts C)=flat_map (args D) (verts D)++flat_map (args C) (verts C)).
 rewrite flat_map_app,!flat_map_concat_map. f_equal;f_equal;apply map_ext_in;intros x X.
 - apply Fresh.own;auto.
 - apply Fresh.other;intro Y;exact (apart _ Y X).
Qed.
Lemma charged x y : Wiring.anc G W y x=true <-> W x=Some y.
Proof.
 rewrite (Wiring.anc_iff _ _ legal). split;[apply depth|apply Wiring.hit].
Qed.
Lemma internal_share y l (Y:live D y) (A:incl l (verts D)) :
 filter (Wiring.anc G W y) l=[].
Proof.
 induction l as [|x l IH];auto. simpl filter.
 destruct (Wiring.anc G W y x) eqn:M0.
 - apply charged in M0. destruct (in_target _ (A _ (or_introl eq_refl)) M0) as [z [N <-]].
   contradiction (apart _ Y (outside_live _ N)).
 - apply IH;intros v V;apply A;right;auto.
Qed.
Lemma external_share z l (A:incl l (slots f zs)) (Z0:outside f 0 z) :
 filter (Wiring.anc G W (key t (inr z))) (map (key t) l)=[].
Proof.
 induction l as [|a l IH];auto. cbn [map filter].
 destruct (Wiring.anc G W _ _) eqn:M0.
 - apply charged in M0.
   pose proof (out_live _ (proj2 (c_live a) (c_slot _ (A _ (or_introl eq_refl)))) M0) as D0.
   contradiction (apart _ (proj1 D0) (outside_live _ Z0)).
 - apply IH;intros v V;apply A;right;auto.
Qed.
Lemma from_ports y l (Y:rooted D y) (A:incl l (slots f zs)) :
 length (filter (Wiring.anc G W y) (map (key t) l))=count_occ adec l (inl (name D y)).
Proof.
 induction l as [|a l IH];auto. cbn [map filter count_occ].
 specialize (IH ltac:(intros v V;apply A;right;auto)).
 pose proof (A _ (or_introl eq_refl)) as X.
 assert (R0:Wiring.anc G W y (key t a)=true <-> a=inl (name D y)).
 { rewrite charged,(w_out _ (c_slot _ X)). split.
   - destruct a as [n|z];[|discriminate]. destruct (c_valid _ X) as [x [P [<- _]]].
     simpl hook. rewrite (lookup _ P). congruence.
   - intro E. rewrite E;cbn [hook];now rewrite (lookup _ Y). }
 destruct (Wiring.anc G W y (key t a)),(adec a (inl (name D y)));simpl;intuition congruence.
Qed.
Lemma from_input z l (A:incl l (verts D)) :
 length (filter (Wiring.anc G W (key t (inr z))) l)=
 length (filter (sent f z) (flat_map (variables f D) l)).
Proof.
 induction l as [|x l IH];auto. cbn [flat_map filter].
 specialize (IH ltac:(intros v V;apply A;right;auto)).
 pose proof (charged x (key t (inr z))) as R0.
 rewrite (w_input x (A _ (or_introl eq_refl))) in R0.
 unfold variables at 1;unfold deploy,bind in R0.
 destruct (label D x) as [b|a] eqn:E.
 - destruct (Wiring.anc _ _ _ _);[discriminate (proj1 R0 eq_refl)|exact IH].
 - destruct (remove_label f a).
   + cbn [app filter sent]. unfold sent at 1.
     destruct (Wiring.anc _ _ _ _) eqn:K,(adec (redirect f 0 a) (inr z)) as [H|H];simpl;auto.
     * exfalso;apply H. apply (unique_key t);injection (proj1 R0 eq_refl);auto.
     * rewrite H in R0. discriminate (proj2 R0 eq_refl).
   + destruct (Wiring.anc _ _ _ _);[discriminate (proj1 R0 eq_refl)|exact IH].
Qed.
Lemma heads_in : incl (Wiring.heads D) (verts D).
Proof. intros x X. exact (incoming_live (well D) x X). Qed.
Lemma in_charge x (X:rooted D x) : Wiring.load G W x=debit f zs (name D x).
Proof.
 unfold Wiring.load. rewrite edge_list,filter_app,(internal_share x (proj1 X) heads_in).
 cbn [app]. apply from_ports;auto;apply incl_refl.
Qed.
Lemma out_charge z (Z0:outside f 0 z) : Wiring.load G W (key t (inr z))=incoming_amount f D z.
Proof.
 unfold Wiring.load. rewrite edge_list,filter_app,(external_share z (incl_refl _) Z0),app_nil_r.
 apply from_input;exact heads_in.
Qed.
Lemma load_cases y (H:0<Wiring.load G W y) :
 rooted D y \/ exists z, outside f 0 z /\ key t (inr z)=y.
Proof.
 unfold Wiring.load in H. destruct (filter _ _) as [|x l] eqn:K;[simpl in H;lia|].
 assert (In x (filter (Wiring.anc G W y) (Wiring.heads G))) by (rewrite K;left;auto).
 apply filter_In in H0 as [_ Y];apply charged in Y.
 destruct (part_cases juxtaposed _ (proj1 (typed _ Y))) as [X|X].
 - right;exact (in_target _ X Y).
 - left;exact (out_live _ X Y).
Qed.
Lemma input_roots x (X:rooted D x) : roots G x=Wiring.load G W x+remains f r (inl (name D x)).
Proof.
 destruct (@J x X) as [k [K H]].
 rewrite in_charge;auto. rewrite (retained_amount S R K).
 rewrite <-(proj1 (proj2 (proj1 (proj2 juxtaposed) x (proj1 X))));auto.
Qed.
Lemma extra_roots z (N:outside f 0 z) :
 roots G (key t (inr z))=Wiring.load G W (key t (inr z))+remains f r (inr z).
Proof.
 rewrite out_charge;auto.
 rewrite <-(proj1 (proj2 (proj2 (proj2 juxtaposed) _ (outside_live _ N)))).
 change (B (token t (key t (inr z)))=incoming_amount f D z+remains f r (inr z)).
 rewrite decode_key,M. simpl;lia.
Qed.
Lemma within : Wiring.valid G W.
Proof.
 split;[exact legal|]. intros y. destruct (Nat.eq_dec (Wiring.load G W y) 0);[lia|].
 change (Wiring.load G W y<=roots G y).
 destruct (@load_cases y ltac:(lia)) as [Y|[z [H <-]]].
 - rewrite (input_roots Y);lia.
 - rewrite (extra_roots _ H);lia.
Qed.
Lemma board_properties : board_ok D C G W.
Proof.
 split;[exact juxtaposed|]. split;[exact g_ok|].
 split;[exact within|]. split;[exact coheres|].
 split;intros x y X H;[|exact (out_live _ X H)].
 destruct (in_target _ X H) as [z [K <-]]. apply outside_live;auto.
Qed.

Let P:=output G W.
Definition footing x := if in_dec Nat.eq_dec x (verts D) then inl (name D x) else token t x.
Lemma address_info a (A:valid_address f D 0 a) :
 live P (place D t a) /\ footing (place D t a)=a /\ roots P (place D t a)=remains f r a.
Proof.
 destruct a as [n|z].
 - destruct A as [x [X [<- _]]]. simpl place. rewrite (lookup _ X).
   split.
   + apply Wiring.alive;split;[exact (proj1 (part_left juxtaposed _ (proj1 X)))|exact (fixed X)].
   + split;[unfold footing;destruct in_dec;[auto|contradiction (n (proj1 X))]|].
     change (roots G x-Wiring.load G W x=remains f r (inl (name D x))).
     rewrite (input_roots X);lia.
 - change (outside f 0 z) in A. simpl place.
   pose proof (outside_live _ A) as Y. split.
   + apply Wiring.alive;split;[exact (proj1 (part_right juxtaposed _ Y))|].
     rewrite w_out;[reflexivity|now apply c_live].
   + split;[unfold footing;destruct in_dec as [U0|U0];[contradiction (apart _ U0 Y)|apply decode_key]|].
     change (roots G (key t (inr z))-Wiring.load G W (key t (inr z))=remains f r (inr z)).
     rewrite (extra_roots _ A);lia.
Qed.
Lemma result_cases u : live P u ->
 (live D u /\ retained f (label D u)=true) \/
 exists z, outside f 0 z /\ key t (inr z)=u.
Proof.
 intro X;apply Wiring.alive in X as [X K].
 destruct (part_cases juxtaposed _ X) as [Y|Y].
 - left;split;auto. rewrite (w_input _ Y) in K.
   unfold retained,deploy,bind in *. destruct (label D u);auto.
   destruct (remove_label f n);[discriminate|reflexivity].
 - right;destruct (c_inv _ Y) as [a [Z0 <-]]. rewrite (w_out _ Z0) in K.
   destruct a as [n|z];[discriminate|].
   apply key_set in Z0. exists z;split;auto;apply (proj2 Z);auto.
Qed.
Lemma root_scope u (Y:rooted P u) : valid_address f D 0 (footing u) /\
                                     place D t (footing u)=u.
Proof.
 destruct (result_cases _ (proj1 Y)) as [[X K]|[z [A <-]]].
 - unfold footing;destruct in_dec;[|contradiction].
   assert (N:rooted D u).
   { split;auto. rewrite (proj1 (proj2 (proj1 (proj2 juxtaposed) u X))).
     destruct Y as [_ Y]. change (0<roots G u-Wiring.load G W u) in Y. lia. }
   split;[exists u;auto|apply lookup;auto].
 - pose proof (proj1 (proj2 (address_info (inr z) A))) as E. simpl place in E. rewrite E. split;auto.
Qed.
Definition result_name x := who f r (footing x).
Lemma root_record u (Y:rooted P u) : register f (result_name u)=Some (footing u,roots P u).
Proof.
 destruct (root_scope Y) as [H K]. pose proof (proj2 (proj2 (address_info _ H))) as N.
 rewrite K in N;rewrite N. apply address_pos. rewrite <-N;exact (proj2 Y).
Qed.
Definition wired_result : named.
Proof.
 refine (@Named P result_name (output_ok g_ok within) _).
 intros u v Y X K. pose proof (root_record Y) as A. rewrite K,(root_record X) in A.
 injection A as E _. rewrite <- (proj2 (root_scope Y)), <- E;exact (proj2 (root_scope X)).
Defined.
Definition wire_chart :=
 {|copy:=fun _ x=>x;extra:=fun _ z=>key t (inr z);owner:=seek D|}.
Lemma locate_wire i a : locate wire_chart i a=place D t a.
Proof. destruct a;reflexivity. Qed.
Lemma rooted_place n a k (K:register f n=Some (a,k)) :
 valid_address f D 0 a /\ rooted P (place D t a) /\
 result_name (place D t a)=n /\ roots P (place D t a)=k.
Proof.
 destruct (plan_root S _ K) as [A N].
 destruct (address_info _ A) as [X [H M0]]. unfold result_name;rewrite H.
 destruct (recorded_at n S R K) as [E J0].
 split;auto. split;[split;[exact X|lia]|split;congruence].
Qed.
Lemma connect_input x (X:live D x) : resolve G W x=route f D wire_chart 0 x.
Proof.
 pose proof (w_input x X) as N.
 unfold deploy,bind in N. unfold route;destruct (label D x) as [b|a] eqn:H.
 - exact (Wiring.unchanged G _ _ N).
 - destruct (remove_label f a) eqn:K;[|exact (Wiring.unchanged G _ _ N)].
   destruct (@T a (ex_intro _ x (conj X H)) K) as [z [J0 X0]].
   rewrite J0 in N|-*. exact (one_hop _ N).
Qed.
Lemma connect_outer a (A:In a (slots f zs)) : resolve G W (key t a)=locate wire_chart 0 a.
Proof.
 pose proof (w_out _ (c_slot _ A)) as N. destruct a as [n|z].
 - exact (one_hop _ N).
 - exact (Wiring.unchanged G _ _ N).
Qed.
Lemma wire_render : renders f D wired_result wire_chart.
Proof.
 constructor.
 - exact (lookup D).
 - exact (plan_used S).
 - intros i x H X K. assert (i=0) by lia;subst i.
   destruct (part_left juxtaposed _ X) as [Y N].
   split.
   + change (live P x);apply Wiring.alive;split;auto. rewrite (w_input _ X).
     unfold deploy,bind. destruct (label D x);auto. simpl in K.
     destruct (remove_label f n);intuition discriminate.
   + split;[exact N|]. change (map (resolve G W) (args G x)=map (route f D wire_chart 0) (args D x)).
     pose proof (proj2 (proj2 (proj1 (proj2 juxtaposed) _ X))) as E.
     rewrite map_id in E;rewrite <-E. apply map_ext_in. intros y A.
     apply connect_input. exact (closed_args (well D) _ _ X A).
 - intros i z H A. assert (i=0) by lia;subst i.
   pose proof (outside_live _ A) as Y. split;[exact (proj1 (address_info (inr z) A))|].
   split;[exact (letter _ (proj1 (c_live _) Y))|].
   split.
   + change (map (resolve G W) (args G (key t (inr z)))=map (locate wire_chart 0) (successors f 0 z)).
     pose proof (proj2 (proj2 (proj2 (proj2 juxtaposed) _ Y))) as E.
     rewrite map_id in E;rewrite <-E.
     change (map (resolve G W) (cargs f t (token t (key t (inr z))))=
             map (locate wire_chart 0) (successors f 0 z)).
     rewrite decode_key;cbn [cargs];rewrite map_map.
     apply map_ext_in;intros a N. apply connect_outer,in_flat_map;exists z;split;auto;apply (proj2 Z);auto.
   + intros;eapply plan_edge;eauto.
 - intros u X;exists 0;split;[apply nonempty|].
   destruct (result_cases u X) as [[A N]|[z [A N]]].
   + left;exists u;auto.
   + right;exists z;auto.
 - intros u Y;exists (footing u). split;[exact (root_record Y)|exact (eq_trans (locate_wire _ _) (proj2 (root_scope Y)))].
 - intros n a k K. rewrite !locate_wire. exact (rooted_place n K).
Qed.
Lemma wire_embed : embeds f D wire_chart.
Proof.
 intros i j a b [X K] [Y A] N. assert (i=0) by lia. assert (j=0) by lia. subst i j.
 split;auto. destruct a as [x|z],b as [y|w];cbn [copy extra wire_chart] in N.
 - congruence.
 - subst x;contradiction (apart _ (proj1 K) (outside_live _ A)).
 - subst y;contradiction (apart _ (proj1 A) (outside_live _ K)).
 - apply unique_key in N;auto.
Qed.
Lemma result_drawn : drawn f D wired_result.
Proof.
 exists wire_chart;split;[exact wire_render|]. split;[exact wire_embed|exact (plan_limit S)].
Qed.
End One.

Section Reconnect.
Context {f:plan} {D E:named} {zs:list nat} {t:nat} {B:address->nat}.
Hypotheses (I:count f=1) (Z:enumerates f zs)
 (S:sound_plan f D) (A:aligned D E) (T:binds_out f D)
 (F:fresh_for D f zs t) (F':fresh_for E f zs t).
Let C:=outside_graph f B zs t.
Let W:=wiring f D C t.
Let V:=wiring f E C t.
Lemma bindings : uniform D E W V.
Proof.
 exists (bind f t). split;intros x a X Y;unfold W,V,C;rewrite w_input,Y;auto.
Qed.
Lemma agrees : compatible_right D E C W V (transport D E).
Proof.
 split.
 - intros x y a X Y K J. unfold W,V,C;rewrite !w_input,K,J;auto.
   unfold deploy,bind. destruct (remove_label f a) eqn:R;[|exact Logic.I].
   destruct (T (ex_intro _ x (conj X K)) R) as [z [Q N]]. rewrite Q.
   apply bisim_refl;[exact (@c_ok f D zs t B Z S)|exact (@outside_live f zs t B Z z N)].
 - intros x X. destruct (@c_inv f zs t B _ X) as [a [P <-]].
   unfold V,W,C;rewrite (@w_out f E zs t B I F' _ P),(@w_out f D zs t B I F _ P).
   destruct a as [n|z];[|reflexivity]. cbn [hook option_map transport].
   apply key_set in P. destruct (@c_valid f D zs Z S _ P) as [u [U [<- _]]].
   rewrite (lookup _ U);reflexivity.
Qed.
Lemma disjoint_fresh FV FL (HV:forall x,In x FV -> x<t) (HL:forall a,In a FL -> a<t) :
 clear_context FV FL C W.
Proof.
 split.
 - intros x X Y. destruct (@c_inv f zs t B _ X) as [a [_ <-]]. specialize (HV _ Y).
   unfold key in HV;lia.
 - intros x a y X H K Y. destruct (@c_inv f zs t B _ X) as [b [P <-]].
   unfold W,C in K. rewrite (@w_out f D zs t B I F _ P) in K.
   destruct b as [n|z];[|discriminate]. change (cmark f t (token t (key t (inl n)))=inr a) in H.
   rewrite decode_key in H. cbn [cmark] in H;injection H as H. specialize (HL _ Y);lia.
Qed.
Lemma draws_pair P Q (R:renders f D P (@wire_chart D t))
 (R':renders f E Q (@wire_chart E t)) :
 aligned P Q /\ (forall x y,mates P Q x y -> mates D E x y \/ (live C x /\ x=y)).
Proof.
 split.
 - split;[exact (cover_fibres R R')|].
   intros y Y;destruct (cover_fibres R' R Y);eauto using mate_rev.
 - intros x y [X [Y [N M]]].
   destruct (root_out R X) as [a [K L]],(root_out R' Y) as [b [H J]].
   rewrite <-N,<-M,K in H. inversion H;subst b.
   pose proof (proj1 (root_in R _ K)) as V0.
   rewrite <-L,<-J. destruct a as [n|z].
   + left. destruct V0 as [u [U [<- _]]]. destruct (proj1 A _ U) as [v Z0].
     change (mates D E (seek D (name D u)) (seek E (name D u))).
     rewrite (lookup _ U),(proj1 (proj2 (proj2 Z0))),(lookup _ (proj1 (proj2 Z0)));auto.
   + right;split;[exact (@outside_live _ zs t B Z z V0)|reflexivity].
Qed.
End Reconnect.

Theorem reattach f (D E:named) zs (FV FL:list nat) :
 count f=1 -> enumerates f zs -> sound_plan f D -> aligned D E ->
 unrooted f D -> unrooted f E -> binds_out f D -> binds_out f E ->
 passive f -> budget f D zs -> (forall a,remove_label f a=true -> demand D a=demand E a) ->
 exists P Q C G H W V eta, extension D E P Q C G H W V eta /\
 drawn f D P /\ drawn f E Q /\ uniform D E W V /\ clear_context FV FL C W.
Proof.
 intros I Z S A U U' T T' L J M.
 destruct (finite_reg S) as [r R]. change (entries f r) in R.
 destruct (Fresh.high ((fresh_list D f zs++fresh_list E f zs)++(FV++FL))) as [t K].
 assert (F:fresh_for D f zs t).
 { apply fresh_list_ok. intros;apply K,in_or_app;left;apply in_or_app;auto. }
 assert (F':fresh_for E f zs t).
 { apply fresh_list_ok. intros;apply K,in_or_app;left;apply in_or_app;auto. }
 assert (HV:forall x,In x FV -> x<t) by (intros;apply K,in_or_app;right;apply in_or_app;auto).
 assert (HL:forall x,In x FL -> x<t) by (intros;apply K,in_or_app;right;apply in_or_app;auto).
 set (B:=payload f D r). set (C:=outside_graph f B zs t).
 assert (H:forall a,B a=payload f D r a) by reflexivity.
 assert (H':forall a,B a=payload f E r a).
 { intros [n|z];[reflexivity|]. unfold B,payload. rewrite (same_amount f D E z M);auto. }
 pose proof (cut_transfer I S A U' T') as S'.
 pose proof (budget_transfer A J) as J'.
 set (P:=wired_result I Z R S U T J F H).
 set (Q:=wired_result I Z R S' U' T' J' F' H').
 destruct (@draws_pair f D E zs t B Z A P Q (wire_render I Z R S U T J F H)
         (wire_render I Z R S' U' T' J' F' H')) as [Align Inherit].
 exists P,Q,C,(Fresh.combine D C),(Fresh.combine E C),(wiring f D C t),(wiring f E C t),(transport D E).
 split.
 - constructor.
   + exact (@c_ok f D zs t B Z S).
   + exact (board_properties I Z R S U T L J F H).
   + exact (board_properties I Z R S' U' T' L J' F' H').
   + exact A.
   + exact (per_root A).
   + exact (@agrees f D E zs t B I Z S T F F').
   + reflexivity.
   + reflexivity.
   + exact Align.
   + exact Inherit.
 - split;[exact (result_drawn I Z R S U T J F H)|].
   split;[exact (result_drawn I Z R S' U' T' J' F' H')|].
   split;[exact (@bindings f D E zs t B)|exact (@disjoint_fresh f D zs t B I F FV FL HV HL)].
Qed.
