From Coq Require Import List Arith Bool Lia.
Require Import Sharing Indexed RootMaps Interface Frames Single Draw Stack.
Import ListNotations.
Set Implicit Arguments.
Lemma finite_pick n (R:nat->list nat->Prop) :
 (forall i,i<n -> exists l,R i l) ->
 exists F:nat->list nat,forall i,i<n -> R i (F i).
Proof.
 induction n as [|n IH];intro A;[exists (fun _=>[]);intros;lia|].
 destruct (IH ltac:(intros;apply A;lia)) as [F H].
 destruct (A n ltac:(lia)) as [l L].
 exists (fun i=>if Nat.eq_dec i n then l else F i).
 intros i I;destruct Nat.eq_dec;[subst;auto|apply H;lia].
Qed.
Section Layer.
Context {f g:plan} {L:nat->option nat} {D P:named}.
Hypotheses (A:labels D L) (W:family_draw f D P) (G:sound_plan g P).
Let h:=stack f g L.
Lemma layer k (K:k<total f g) :
 exists U c,local_draw f D (row f k) U c /\ sound_plan g U /\ indexed P U.
Proof.
 destruct (W (proj1 (indices f g K))) as [U [[c [B _]] Z]].
 exists U,c;split;auto. split;auto. exact (transfer_sound G (share_face Z)).
Qed.
Lemma lift_valid k a (K:k<total f g) (T:valid_address g P (col f k) a) :
 valid_address h D k (lift2 f a).
Proof.
 destruct (layer K) as [U [c [R [_ S]]]].
 eapply (@lift2_ok f g L D k (row f k) (col f k) U c);auto.
 eapply valid_mate;[exact (share_face S)|exact T].
Qed.
Lemma redirected k a (K:k<total f g) (T:pointed_at f D (row f k) a) :
 valid_address h D k (reroute f g L (row f k) (col f k) a).
Proof.
 destruct (layer K) as [U [c [R [H S]]]].
 destruct (incident R T) as [V J].
 pose proof (label_at f _ _ A V) as M.
 rewrite <- (proj1 (proj2 (local_node R _ (point f _ _ _ V)))) in M.
 unfold reroute. destruct (kind f L _ a) as [b|] eqn:E.
 - destruct (remove_label g b) eqn:B.
   + apply lift_valid;auto. apply (plan_used G);auto;[apply indices;auto|].
     apply (proj1 (proj2 (proj2 (share_face S))) b).
     exists (place c 0 (addr D a));split;auto. destruct (label U _);inversion M;auto.
   + apply lift1_ok;auto;rewrite E;auto.
 - apply lift1_ok;auto;rewrite E;auto.
Qed.
Lemma all_redirects k b (K:k<total f g) (T:positive D b) (B:remove_label h b=true) :
 valid_address h D k (redirect h k b).
Proof.
 change (valid_address h D k (redir f g L (row f k) (col f k) b)).
 unfold redir. destruct (remove_label f b) eqn:H.
 - apply redirected;auto. right;exists b;auto.
 - apply lift_valid;auto. apply (plan_used G);[exact (proj2 (indices f g K))| |].
   + destruct (layer K) as [U [c [R [_ S]]]].
     apply (proj1 (proj2 (proj2 (share_face S))) b). apply (pos_direct R);split;auto.
   + simpl in B. rewrite H in B;auto.
Qed.
Lemma all_edges k z a (K:k<total f g) (Z:outside h k z) (T:In a (successors h k z)) :
 valid_address h D k a.
Proof.
 unfold h in Z,T;cbn [stack outside successors] in Z,T.
 unfold extsucc in T;unfold extpred in Z. destruct (unpack z) as [u|u];apply in_map_iff in T;
 destruct T as [e [<- Y]].
 - apply redirected;auto. left;exists u;intuition.
 - apply lift_valid;auto. eapply (plan_edge G);[exact (proj2 (indices f g K))|exact Z|exact Y].
Qed.
Lemma all_leaf k z b (K:k<total f g) (Z:outside h k z) (B:mark h k z=inr b) :
 successors h k z=[].
Proof.
 unfold h in *;cbn [stack outside successors mark] in Z,B|-*.
 unfold extpred in Z;unfold extmark in B;unfold extsucc.
 destruct (unpack z) as [u|u].
 - destruct (W (proj1 (indices f g K))) as [U [R _]].
   pose proof (@plan_leaf _ _ (plan_sound R) 0 u b (Nat.lt_0_succ 0) (proj1 Z) B) as H.
   cbn [single successors] in H. now rewrite H.
 - rewrite (@plan_leaf _ _ G _ u b (proj2 (indices f g K)) Z B);auto.
Qed.
End Layer.

Section Register.
Context {f g:plan} {L:nat->option nat} {D P:named}.
Hypotheses (A:labels D L) (W:family_draw f D P) (G:sound_plan g P).
Let h:=stack f g L.
Lemma outer_slot n (B:exists x,rooted P x /\ name P x=n) :
 exists k,register f n=Some (slot f n,k).
Proof.
 destruct (W (nonempty f)) as [U [[c [R _]] S]].
 destruct B as [x [X <-]]. destruct (proj1 (proj1 (proj2 S)) _ X) as [y M].
 rewrite (proj1 (proj2 (proj2 M))). exists (roots U y).
 exact (proj1 (@local_root f D 0 U c R y (proj1 (proj2 M)))).
Qed.
Lemma inject_slots x y (X:valid_address g P 0 x) (Y:valid_address g P 0 y) :
 lift2 f x=lift2 f y -> x=y.
Proof.
 destruct x as [n|z],y as [m|u];simpl;intro E.
 - apply fresh_old in E. destruct X as [x [R [N _]]],Y as [y [T [M _]]].
   destruct (outer_slot (ex_intro _ x (conj R N))) as [k K].
   destruct (outer_slot (ex_intro _ y (conj T M))) as [j J].
   destruct (W (nonempty f)) as [U [B _]]. f_equal.
   rewrite E in K. exact (@plan_inj _ _ (plan_sound B) n m _ k j K J).
 - contradiction (diff _ _ E).
 - contradiction (diff _ _ (eq_sym E)).
 - unfold new in *. inversion E;f_equal;lia.
Qed.
Lemma root_source n a k (H:register h n=Some (a,k)) :
 exists b,register g n=Some (b,k) /\ a=lift2 f b.
Proof.
 unfold h in H. cbn [register stack] in H.
 destruct (register g n) as [[b j]|] eqn:J;inversion H;subst;eauto.
Qed.
Lemma reg_limit : limits h D.
Proof.
 intros n i k H. destruct (root_source n H) as [[p|z] [B E]];[|discriminate].
 destruct (plan_limit G n B) as [x [X [N K]]]. subst p.
 destruct (W (nonempty f)) as [U [[c [R [_ M]]] S]].
 destruct (proj1 (proj1 (proj2 S)) _ X) as [y Y].
 rewrite (proj1 (proj2 (proj2 Y))) in E.
 pose proof (proj1 (@local_root f D 0 U c R y (proj1 (proj2 Y)))) as V.
 simpl in E. destruct (slot f (name U y)) as [p|z] eqn:H0;inversion E;subst.
 destruct (@M _ _ _ V) as [t [T [B' N']]]. exists t;split;auto. split;auto.
 pose proof (proj2 (proj2 (proj2 Y)));lia.
Qed.
Lemma extfinite :
 exists out:nat->list nat, forall k z,k<count h -> (outside h k z <-> In z (out k)).
Proof.
 destruct (finite_out G) as [o I].
 assert (Z:exists F:nat->list nat,forall i,i<count f -> forall z,outside f i z <-> In z (F i)).
 { apply (@finite_pick (count f) (fun i l=>forall z,outside f i z <-> In z l)). intros i J. destruct (W J) as [U [R _]].
   destruct (finite_out (plan_sound R)) as [t T]. exists (t 0). intros z;apply (T 0 z (Nat.lt_0_succ 0)). }
 destruct Z as [F Y]. exists (fun k=>map old (filter (fun z=>retained g (mark f (row f k) z)) (F (row f k)))++map new (o (col f k))).
 intros k z K. destruct (indices f g K) as [R T].
 unfold h. cbn [outside stack]. unfold extpred.
 rewrite in_app_iff,!in_map_iff. split.
 - pose proof (classify z) as B. destruct (unpack z) as [u|u].
   + intros [U H]. left. exists u;split;auto. apply filter_In;split;auto. apply Y;auto.
   + intro X. right. exists u;split;auto. apply I;auto.
 - intros [[u [<- X]]|[u [<- X]]].
   + rewrite even_l. apply filter_In in X. rewrite (Y _ R);auto.
   + rewrite odd_r. apply I;auto.
Qed.
Theorem stack_sound : sound_plan h D.
Proof.
 constructor.
 - exact extfinite.
 - destruct (finite_reg G) as [l B]. exists l. intros n a k Z.
   destruct (root_source n Z) as [b [T _]]. eapply B;eauto.
 - intros;eapply all_redirects;eauto.
 - intros;eapply all_edges;eauto.
 - intros;eapply all_leaf;eauto.
 - intros n a k H. destruct (root_source n H) as [b [B ->]].
   destruct (plan_root G n B) as [V K]. split;auto.
   apply (lift_valid A W G _ (size f g)). now rewrite col0.
 - intros n m a k j H J. destruct (root_source n H) as [b [B ->]].
   destruct (root_source m J) as [t [T E]].
   pose proof (inject_slots b t (proj1 (plan_root G n B)) (proj1 (plan_root G m T)) E).
   subst. eapply (plan_inj G);eauto.
 - exact reg_limit.
Qed.
End Register.

Section Support.
Context {f g:plan} {L:nat->option nat} {D P:named}.
Hypotheses (A:labels D L) (W:family_draw f D P)
 (S:supported f D) (T:supported g P).
Let h:=stack f g L.
Lemma old_edge k a (K:k<total f g) (B:pointed_at f D (row f k) a) :
 pointed_at h D k (reroute f g L (row f k) (col f k) a).
Proof.
 destruct B as [[z [Z Y]]|[b [J [V U]]]].
 - left. exists (old z).
   destruct (W (proj1 (indices f g K))) as [M [[c [R _]] _]].
   destruct (@outside_internal f D _ M c R z a Z Y) as [b E].
   unfold h;cbn [stack outside successors]. unfold extpred,extsucc.
   rewrite even_l,E. split;[split;auto|apply in_map;auto].
 - right. exists b. unfold h; cbn [stack remove_label redirect].
   unfold redir;rewrite J,U;auto.
Qed.
Lemma new_edge j a (J:j<count g) (B:pointed_at g P j a) :
 exists k,k<count h /\ pointed_at h D k (lift2 f a).
Proof.
 destruct (@zip f g 0 j (nonempty f) J) as [k [K [X Y]]].
 exists k;split;auto. destruct B as [[z [Z H]]|[b [B [V R]]]].
 - left;exists (new z). unfold h;cbn [stack outside successors].
   unfold extpred,extsucc. rewrite odd_r,Y;split;auto. apply in_map;auto.
 - destruct (W (proj1 (indices f g K))) as [U [[c [M _]] Z]].
   apply (proj1 (proj2 (proj2 (share_face Z))) b) in V.
   destruct (@trace_in f D L _ U c b M A V) as [[Q N]|[d [F H]]].
   + right;exists b. unfold h;cbn [stack redirect remove_label].
     unfold redir;rewrite N,Y,B,R;auto.
   + pose proof (old_edge K F) as H0.
     unfold reroute in H0. rewrite H,Y,B,R in H0. exact H0.
Qed.
Theorem stack_supported : supported h D.
Proof.
 intros x X V. unfold h in V. rewrite retained_both in V. apply andb_true_iff in V.
 destruct V as [U J]. destruct (@S x X U) as [[n N]|[i [I B]]].
 - destruct (W (nonempty f)) as [Y [[c [R _]] Z]].
   destruct (@root_in _ _ _ _ R n _ _ N) as [_ [H [C M]]].
   destruct (proj2 (proj1 (proj2 Z)) _ H) as [p E].
   destruct E as [P0 [_ [A0 B0]]].
   pose proof (retained_pair g (share_face Z) (conj P0 (conj H (conj A0 B0)))) as J1.
   assert (K:retained g (label P p)=true).
   { rewrite J1. simpl. rewrite (owner_ok R X).
     rewrite (proj1 (proj2 (@inside_data _ _ _ _ R 0 x (Nat.lt_0_succ 0) (proj1 X) U)));auto. }
   specialize (T P0 K). rewrite A0,B0,C,M in T.
   destruct T as [[m F]|[j [F Q]]].
   + left. exists m. unfold h;cbn [stack register]. rewrite F.
     cbn [option_map fst snd lift2]. unfold slot. rewrite N;auto.
   + right. destruct (@new_edge j (inl n) F Q) as [k [L1 L2]]. exists k;split;auto.
     cbn [lift2] in L2. unfold slot in L2. rewrite N in L2;auto.
 - right. destruct (@zip f g i 0 I (nonempty g)) as [k [K [E _]]].
   exists k. split;auto. subst i.
   pose proof (@old_edge k (inl (name D x)) K B) as M.
   unfold reroute in M. cbn [kind] in M. rewrite (A X) in M.
   destruct (label D x);auto. simpl in J. apply negb_true_iff in J.
   simpl in M. rewrite J in M;auto.
Qed.
End Support.
