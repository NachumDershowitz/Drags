(* Compare the original drawing to a reattachment, including vertices
   not reachable from a root. The relation is many-to-many: both the
   intermediate sum and every individual summand may have been shared. *)
From Coq Require Import List Arith Bool Lia.
Require Import Sharing Indexed ChurchRosser Interface Frames Layout Tests Protocol CutPlan.
Set Implicit Arguments.

Local Lemma paired_slots {U V:Type} (R:U->V->Prop) (S:relation)
 (a:U->nat) (b:V->nat) xs ys :
 Forall2 R xs ys ->
 (forall x y,In x xs -> R x y -> S (a x) (b y)) ->
 Forall2 S (map a xs) (map b ys).
Proof.
 induction 1;intros K;simpl;constructor;[apply K;simpl;auto|].
 apply IHForall2. intros;apply K;simpl;auto.
Qed.
Local Lemma sliced_slots (R S:relation) (g a b:nat->nat) xs ys :
 Forall2 R (map g xs) ys ->
 (forall x y,In x xs -> R (g x) y -> S (a x) (b y)) ->
 Forall2 S (map a xs) (map b ys).
Proof.
 revert ys. induction xs;intros ys K T;inversion K;subst;simpl;constructor.
 - apply T;simpl;auto.
 - apply IHxs;auto. intros;apply T;simpl;auto.
Qed.

Section Projection.
Context {f:plan} {q:nat->nat} {l:layout} {D0 D X:named} {t:trial}
 {p:nat->nat->nat} {m:nat->bool} {d:nat->nat*nat} {b:bool}
 {A:piece->named} {Z P:named} {r w:chart}.
Let U:=universe (sample t).
Let h:=restore f l m d.
Let g:=slice D0 t p.
Let G c:=A (c,b).
Hypotheses (L:allocation f q l) (T:specifies f q l t) (F:face D0 D)
 (N:forall c a,~occurs D (p c a)) (J:forall c a,d (p c a)=(c,a))
 (M:exact_mask D0 t p U m)
 (Slices:forall c, In c U -> drawn (g c) D (G c))
 (Sum:forms A (side b U) Z)
 (Draw:renders f D X r) (Again:renders h Z P w).
Local Lemma in_sum c (C:member f l c) : provides (G c) Z.
Proof. apply Sum,in_map_iff. exists c;split;auto. apply (members T),C. Qed.
Local Lemma plane c (C:member f l c) : exists s,renders (g c) D (G c) s.
Proof.
 destruct (Slices c (proj2 (members T c) C)) as [s [R _]]. eauto.
Qed.
Local Lemma keep_slice c a : retained (g c) a=retained f a.
Proof.
 destruct a;auto. change (negb (deleted t n)=negb (remove_label f n)).
 rewrite (deletion T);auto.
Qed.
Local Lemma keep_original x (H:live D x) : retained h (label D x)=true.
Proof.
 destruct (label D x) eqn:K;auto.
 change (negb (m n)=true). destruct (m n) eqn:Y;auto.
 destruct (proj1 (M n) Y) as [c [a [_ [_ ->]]]]. exfalso;apply (@N c a). exists x;auto.
Qed.
Local Lemma drop_private c a (C:member f l c) (H:active D0 t c a) :
 m (p c a)=true.
Proof. apply M;exists c,a. split;auto. apply (members T);auto. Qed.

Local Definition pair u v :=
 (exists c s x y,member f l c /\ renders (g c) D (G c) s /\
    live D x /\ retained f (label D x)=true /\
    bisim (G c) Z (copy s 0 x) y /\
    copy r (idx l c) x=u /\ copy w 0 y=v) \/
 (exists z,In z (replicas l) /\ extra r (level l z) (origin l z)=u /\ extra w 0 z=v).
Local Lemma main_pair i z (I:i<count f) (O:outside f i z) :
 pair (extra r i z) (extra w 0 (main l i z)).
Proof.
 destruct (main_ok L _ I O) as [R [Y A0]].
 right;exists (main l i z);rewrite Y,A0;auto.
Qed.
Local Lemma along_input c s x y (C:member f l c) (H:renders (g c) D (G c) s)
 (X0:live D x) (K:retained f (label D x)=true)
 (B:bisim (G c) Z (copy s 0 x) y) :
 pair (copy r (idx l c) x) (route h Z w 0 y).
Proof.
 assert (Y:label Z y=label D x).
 { rewrite <- (proj1 (proj2 (proj2 (bisim_step B)))).
   apply (proj1 (proj2 (inside_data H x (nonempty _) X0 ltac:(now rewrite keep_slice)))). }
 assert (E:route h Z w 0 y=copy w 0 y).
 { unfold route. rewrite Y. pose proof (keep_original x X0) as T0.
   destruct (label D x);auto. unfold retained in T0. now apply negb_true_iff in T0;rewrite T0. }
 rewrite E. left;exists c,s,x,y;auto 8.
Qed.
Local Lemma along_argument c s x y (C:member f l c) (H:renders (g c) D (G c) s)
 (Head:incoming D x) (B:bisim (G c) Z (route (g c) D s 0 x) y) :
 pair (route f D r (idx l c) x) (route h Z w 0 y).
Proof.
 assert (X0:live D x) by (apply (incoming_live (well D) _ Head)).
 pose proof (idx_ok L C) as I.
 unfold route at 1. unfold route in B.
 change (remove_label (g c)) with (deleted t) in B. rewrite (deletion T) in B.
 destruct (label D x) as [k|a] eqn:K.
 - apply (along_input x C H X0);auto;rewrite K;auto.
 - destruct (remove_label f a) eqn:E.
   + assert (Pos:positive D a) by (exists x;auto).
     pose proof (used Draw I Pos E) as Y.
     change (redirect (g c) 0 a) with
       (match destination t c a with Some i=>inl i | None=>inr a end) in B.
     rewrite (dests T) in B;unfold dest in B.
     destruct (redirect f (idx l c) a) as [i|z] eqn:R.
     * destruct Y as [v [V [<- W]]]. cbn [locate] in B|-*.
       rewrite (owner_ok H V) in B. rewrite (owner_ok Draw V).
       exact (along_input _ C H (proj1 V) W B).
     * assert (Active:active D0 t c a).
       { unfold active. rewrite (deletion T),(dests T). unfold dest. rewrite R.
         split;auto. split;[apply (proj1 (proj2 (proj2 F)) a);auto|auto]. }
       assert (Y0:label Z y=inr (p c a)).
       { rewrite <- (proj1 (proj2 (proj2 (bisim_step B)))).
         exact (proj1 (proj2 (outside_data H a (nonempty _) Active))). }
       unfold route. rewrite Y0.
       change (remove_label h) with m. rewrite (drop_private C Active).
       change (redirect h 0 (p c a)) with (bind f l d (p c a)).
       unfold bind;rewrite J,R. apply main_pair;auto.
   + apply (along_input x C H X0);auto. rewrite K. unfold retained;rewrite E;auto.
Qed.
Local Lemma reserve_pair c i k (C:member f l c) (S:rsv f q l c=Some (i,k)) :
 pair (locate r (idx l c) (inl i)) (locate w 0 (inl c)).
Proof.
 destruct (plane C) as [s H].
 assert (B:register (g c) c=Some (inl i,k)).
 { cbn [g slice register]. destruct (Nat.eq_dec c c);[|contradiction].
   now rewrite (reserves T),S. }
 destruct (root_in H _ B) as [[x [X0 [<- K]]] [Y [N0 _]]].
 destruct (proj2 (in_sum C) _ Y) as [y [[_ [Y' [N' _]]] V]].
 cbn [locate] in V|-*. rewrite (owner_ok H X0) in V.
 rewrite (owner_ok Draw X0),<-N0,N',(owner_ok Again Y'),<-N',N0.
 rewrite keep_slice in K. left;exists c,s,x,y. split;auto. split;auto. split;[exact (proj1 X0)|auto 8].
Qed.
Local Lemma along_port i a e (I:i<count f) (K:valid_address f D i a)
 (B:connects l i a e) : pair (locate r i a) (locate w 0 (port e)).
Proof.
 destruct a as [n|z],e as [c|y];try contradiction.
 - destruct B as [C [<- <-]]. rewrite <- on_grp.
   exact (reserve_pair (mgrp _ _ _ C) (save_grp f q l c)).
 - change (y=main l i z) in B;subst y. exact (main_pair z I K).
Qed.
Local Lemma projection_sim : simulation X P pair.
Proof.
 intros u v [[c [s [x [y [C [H [X0 [K [B [<- <-]]]]]]]]]]|[z [R [<- <-]]]].
 - destruct (inside_data Draw x (idx_ok L C) X0 K) as [U0 [UX UA]].
   rewrite <- (keep_slice c) in K.
   destruct (inside_data H x (nonempty _) X0 K) as [V0 [VX VA]].
   destruct (bisim_step B) as [_ [Y [BY BA]]].
   assert (KY:retained h (label Z y)=true).
   { rewrite <-BY,VX. exact (keep_original x X0). }
   destruct (inside_data Again y (nonempty _) Y KY) as [W0 [WX WA]].
   split;auto. split;auto. split;[congruence|].
   rewrite UA,WA. rewrite VA in BA.
   eapply sliced_slots;[exact BA|]. intros t0 y0 Head R.
   eapply along_argument;[exact C|exact H| |exact R].
   apply in_flat_map;exists x;auto.
 - destruct (rep_valid L _ R) as [I O].
   destruct (outside_data Draw _ I O) as [U0 [UX [UA Edge]]].
   destruct (outside_data Again z (nonempty _) R) as [W0 [WX [WA _]]].
   split;auto. split;auto. split;[rewrite UX,WX;reflexivity|].
   rewrite UA,WA. cbn [h restore successors]. rewrite map_map.
   eapply paired_slots;[exact (ports_ok L _ R)|].
   intros;apply along_port;auto.
Qed.

Local Lemma original_values u (V:live X u) : exists v,pair u v.
Proof.
 destruct (exhaustive Draw _ V) as [i [I [[x [X0 [K <-]]]|[z [O <-]]]]].
 - assert (C:member f l (base i)) by (constructor;auto).
   destruct (plane C) as [s H].
   assert (K':retained (g (base i)) (label D x)=true) by (now rewrite keep_slice).
   destruct (proj1 (in_sum C) _ (proj1 (inside_data H x (nonempty _) X0 K'))) as [y B].
   exists (copy w 0 y). left;exists (base i),s,x,y;rewrite on_base;auto 8.
 - exists (extra w 0 (main l i z)). exact (main_pair z I O).
Qed.
Local Lemma restored_values v (V:live P v) : exists u,pair u v.
Proof.
 destruct (exhaustive Again _ V) as [i [I Case]].
 change (i<1) in I. assert (i=0) by lia. subst i.
 destruct Case as [[y [Y [K <-]]]|[z [R <-]]].
 - destruct (proj1 (proj2 Sum) _ Y) as [a [x [B N0]]].
   apply in_map_iff in B as [c [<- V0]].
   pose proof (proj1 (members T c) V0) as C.
   destruct (plane C) as [s H].
   destruct (bisim_step N0) as [X0 [_ [U0 _]]].
   destruct (exhaustive H _ X0) as [j [I0 Cases]]. change (j<1) in I0.
   assert (j=0) by lia. subst j.
   destruct Cases as [[k [X1 [K0 <-]]]|[a [A0 <-]]].
   + rewrite keep_slice in K0. exists (copy r (idx l c) k).
     left;exists c,s,k,y;auto 9.
   + rewrite <-U0 in K. change (retained h (label (G c) (extra s 0 a))=true) in K. rewrite (proj1 (proj2 (outside_data H a (nonempty _) A0))) in K.
     change (negb (m (p c a))=true) in K. rewrite (drop_private C A0) in K;discriminate.
 - exists (extra r (level l z) (origin l z));right;exists z;auto.
Qed.
Local Lemma register_pair n a k (R:register f n=Some (a,k)) :
 pair (locate r 0 a) (locate w 0 (put l n a)).
Proof.
 destruct a as [i|z].
 - assert (C:member f l (res n)) by (eapply mres;eauto).
   rewrite <- (on_res l n) at 1.
   apply reserve_pair with (k:=k);auto. apply save_res;auto.
 - apply main_pair;[apply nonempty|exact (proj1 (root_in Draw _ R))].
Qed.
Local Lemma to_register n a k (R:register f n=Some (a,k)) :
 register h n=Some (put l n a,k).
Proof. cbn [h restore register];now rewrite R. Qed.
Local Lemma from_register n b0 k (R:register h n=Some (b0,k)) :
 exists a,register f n=Some (a,k) /\ b0=put l n a.
Proof.
 cbn [h restore register] in R.
 destruct (register f n) as [[a j]|] eqn:E;[|discriminate].
 inversion R;subst. exists a;auto.
Qed.
Local Lemma projection_index : indexed X P.
Proof.
 split.
 - split.
   + intros u V. destruct (original_values _ V) as [v Y]. exists v,pair;auto using projection_sim.
   + intros v V. destruct (restored_values _ V) as [u Y]. exists u,pair;auto using projection_sim.
 - split.
   + split.
     * intros x X0. destruct (root_out Draw X0) as [a [B _]].
       destruct (root_in Again _ (to_register _ B)) as [_ [Y [U1 V1]]].
       exists (locate w 0 (put l (name X x) a));unfold mates;auto.
     * intros y Y. destruct (root_out Again Y) as [a [B _]].
       destruct (from_register _ B) as [e [E _]].
       destruct (root_in Draw _ E) as [_ [X0 [U1 V1]]].
       exists (locate r 0 e);unfold mates;auto.
   + intros x y [X0 [Y [U1 V1]]].
     destruct (root_out Draw X0) as [a [B W]],(root_out Again Y) as [e [E W']].
     rewrite <-U1,<-V1,(to_register _ B) in E. inversion E;subst e.
     exists pair;split;[exact projection_sim|].
     rewrite <-W,<-W'. eapply register_pair;exact B.
Qed.
End Projection.

Theorem project f q l D0 D X t p m d b A Z P :
 allocation f q l -> specifies f q l t -> face D0 D ->
 (forall c a,~occurs D (p c a)) -> (forall c a,d (p c a)=(c,a)) ->
 exact_mask D0 t p (universe (sample t)) m ->
 (forall c, In c (universe (sample t)) -> drawn (slice D0 t p c) D (A (c,b))) ->
 forms A (side b (universe (sample t))) Z ->
 drawn f D X -> drawn (restore f l m d) Z P -> indexed P X.
Proof.
 intros L T F N J M S H [r [Draw _]] [w [Again _]].
 apply named_sym. exact (projection_index L T F N J M S H Draw Again).
Qed.
