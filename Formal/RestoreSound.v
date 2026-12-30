(* Reconstruct the obligations for the one-frame plan. No enumeration
   of the summands is imposed on the chosen sharing representative Z. *)
From Coq Require Import List Arith Lia Bool.
Require Import Sharing Indexed ChurchRosser Interface Frames Draw Stack Layout Tests
 Protocol Reattach CutPlan.
Import ListNotations.
Set Implicit Arguments.

Lemma port_inj a b : port a=port b -> a=b.
Proof.
 destruct a as [i|i],b as [j|j];cbn [port];try congruence.
 intros H;injection H as H. unfold grp,new in H. f_equal;lia.
Qed.
Lemma port_flat f l m d :
 slots (restore f l m d) (replicas l)=map port (flat_map (ports l) (replicas l)).
Proof.
 unfold slots. cbn [successors restore].
 induction (replicas l) as [|y r H];simpl;auto. now rewrite H,map_app.
Qed.
Lemma port_count u a :
 count_occ adec (map port u) (port a)=count_occ adec u a.
Proof.
 induction u as [|x u H];simpl;auto.
 destruct (adec (port x) (port a)) as [E|E], (adec x a) as [K|K];try congruence.
 contradiction (K (port_inj _ _ E)).
Qed.
Lemma stored_zero f l m d n :
 debit (restore f l m d) (replicas l) (res n)=0.
Proof.
 unfold debit. rewrite port_flat. apply count_occ_not_In.
 intros H. apply in_map_iff in H as [[c|y] [H _]];[|discriminate].
 injection H as H. unfold res,grp,old,new in H. lia.
Qed.
Lemma charged_group f q l m d c (L:allocation f q l) (C:In c (batches l)) :
 debit (restore f l m d) (replicas l) (grp c)=q (hole l c).
Proof.
 unfold debit;rewrite port_flat. change (count_occ adec (map port (flat_map (ports l) (replicas l)))
   (port (inl c))=q (hole l c)).
 rewrite port_count;exact (batch_size L adec _ C).
Qed.
Lemma no_retain_group f l m d c : retains (restore f l m d) (inl (grp c)) 0.
Proof.
 left;split;auto. intros n j. cbn [register restore].
 destruct (register f n) as [[[i|z] k]|];simpl;try discriminate.
 intros H. injection H. unfold res,grp,old,new;lia.
Qed.
Lemma connected_slot l j u v b (F:Forall2 (connects l j) u v) :
 In b v -> exists a, In a u /\ connects l j a b.
Proof.
 induction F as [|x y xs ys T F H];simpl;[tauto|].
 intros [<-|B];[exists x;auto|]. destruct (H B) as [a [A Q]];exists a;auto.
Qed.
Lemma row_empty l j v (F:Forall2 (connects l j) [] v) : v=[].
Proof. inversion F;auto. Qed.

Section Reconstruction.
Context {f:plan} {q:nat->nat} {l:layout} {D0 D:named} {t:trial}
 {p:nat->nat->nat} {m:nat->bool} {d:nat->nat*nat} {A:piece->named} {b:bool} {Z:named}.
Let U:=universe (sample t).
Let h:=restore f l m d.
Hypotheses (S:sound_plan f D) (L:allocation f q l) (T:specifies f q l t)
 (R:face D0 D) (N:forall c a,~occurs D (p c a)) (P:forall c a,d (p c a)=(c,a))
 (M:exact_mask D0 t p U m)
 (X:forall c, In c U -> drawn (slice D0 t p c) D (A (c,b)))
 (F:forms A (side b U) Z).

Lemma all_redirect v (V:m v=true) :
 exists z, bind f l d v=inr z /\ In z (replicas l).
Proof.
 destruct (proj1 (M v) V) as [c [a [C [[J [H B]] ->]]]].
 rewrite (dests T) in B. unfold dest in B. rewrite (deletion T) in J.
 assert (I:idx l c<count f) by (apply (idx_ok L), (members T);auto).
 pose proof (@plan_used f D S _ _ I (proj1 (proj1 (proj2 (proj2 R)) a) H) J) as E.
 unfold bind;rewrite P. destruct (redirect f (idx l c) a) as [i|z];[discriminate|].
 exists (main l (idx l c) z);split;auto. apply (@main_ok f q l L _ _ I E).
Qed.
Lemma input_kept x (Y:live D x) : retained h (label D x)=true.
Proof.
 destruct (label D x) as [i|a] eqn:E;auto. cbn [retained remove_label h restore].
 destruct (m a) eqn:V;auto. destruct (proj1 (M a) V) as [c [u [_ [_ J]]]].
 exfalso;apply (@N c u);exists x;split;congruence.
Qed.

(* A reserved summand contributes one named root fibre, of exactly
   the size recorded in the trial. Its label is not private. *)
Lemma packed_root c i k (C:In c U) (V:reserve t c=Some (i,k)) :
 exists z,rooted Z z /\ name Z z=c /\ roots Z z=k /\ retained h (label Z z)=true.
Proof.
 destruct (X _ C) as [g [G _]].
 assert (E:register (slice D0 t p c) c=Some (inl i,k)).
 { cbn [register slice]. rewrite V;destruct (Nat.eq_dec c c);congruence || reflexivity. }
 destruct (root_in G _ E) as [J [Y [H W]]].
 destruct J as [x [B [J K]]]. cbn [locate] in Y,H,W.
 rewrite <-J,(owner_ok G B) in Y,H,W.
 destruct (inside_data G x (nonempty _) (proj1 B) K) as [_ [Q _]].
 assert (I:In (c,b) (side b U)) by (apply in_map_iff;exists c;auto).
 destruct (proj2 (proj1 F _ I) _ Y) as [z [[_ [Z0 [Z1 Z2]]] V0]].
 exists z. split;auto. split;[congruence|split;[congruence|]].
 rewrite <- (proj1 (proj2 (proj2 (bisim_step V0)))),Q. exact (input_kept _ (proj1 B)).
Qed.
Lemma unpacked_root z (Z0:rooted Z z) :
 In (name Z z) U /\ exists i,reserve t (name Z z)=Some (i,roots Z z).
Proof.
 destruct (proj2 (proj2 F) _ Z0) as [u [x [I [Y [_ [J K]]]]]].
 apply in_map_iff in I as [c [<- C]]. destruct (X _ C) as [g [G _]].
 destruct (root_out G Y) as [a [B Q]]. rewrite J,K in B.
 cbn [register slice] in B. destruct (Nat.eq_dec (name Z z) c) as [<-|];[|discriminate].
 split;auto. destruct (reserve t (name Z z)) as [[i k]|] eqn:E;[|discriminate].
 cbn [option_map fst snd] in B. injection B as V W. exists i;congruence.
Qed.

Lemma packed_res n i k (H:register f n=Some (inl i,k)) :
 exists z,rooted Z z /\ name Z z=res n /\ roots Z z=k /\ retained h (label Z z)=true.
Proof.
 apply (@packed_root (res n) i k).
 - apply (members T). eapply mres;eauto.
 - rewrite (reserves T). exact (@save_res f q l n i k H).
Qed.
Lemma group_valid c (I:In c (batches l)) j : valid_address h Z j (inl (grp c)).
Proof.
 assert (C:In (grp c) U) by (apply (members T);constructor;auto).
 assert (H:reserve t (grp c)=Some (hole l c,q (hole l c)))
    by (rewrite (reserves T);apply save_grp).
 destruct (@packed_root _ _ _ C H) as [z [Y [J [_ K]]]]. exists z;auto.
Qed.
Lemma reg_view n e k :
 register h n=Some (e,k) <-> exists a,register f n=Some (a,k) /\ e=put l n a.
Proof.
 cbn [register h restore]. destruct (register f n) as [[a j]|].
 - cbn [option_map fst snd]. split.
   + intro B. injection B as R0 K. exists a;split;congruence.
   + intros [u [W Y]]. injection W as R0 K. congruence.
 - split;[discriminate|intros [a [H _]];discriminate].
Qed.
Lemma restored_budget : budget h Z (replicas l).
Proof.
 intros z Zn. destruct (@unpacked_root z Zn) as [C [i Y]].
 rewrite (reserves T) in Y. apply (proj1 (members T _)) in C.
 remember (name Z z) as u. destruct C as [j J|n v k B|c H].
 - rewrite save_base in Y;discriminate.
 - rewrite (@save_res f q l n v k B) in Y. injection Y as _ K.
   exists k;split.
   + right. exists n;apply reg_view. exists (inl v);auto.
   + unfold h;rewrite stored_zero;lia.
 - rewrite save_grp in Y. injection Y as _ K.
   exists 0;split;[apply no_retain_group|].
   unfold h;rewrite (@charged_group f q l m d c L H);lia.
Qed.
Lemma valid_output n a k (B:register f n=Some (a,k)) :
 valid_address h Z 0 (put l n a) /\ 0<k.
Proof.
 destruct (@plan_root f D S n a k B) as [T0 Q]. split;auto.
 destruct a as [i|z].
 - destruct (@packed_res n i k B) as [u [U0 [J [_ K]]]]. exists u;auto.
 - apply (@main_ok f q l L 0 z (nonempty f) T0).
Qed.
Lemma output_injective n v a e k j (B:register f n=Some (a,k))
 (Y:register f v=Some (e,j)) (G:put l n a=put l v e) : n=v.
Proof.
 destruct a as [i|z],e as [w|u];try discriminate.
 - cbn [put] in G;injection G as G. unfold res,old,new in G. lia.
 - pose proof (proj1 (@plan_root f D S n _ _ B)) as Z1.
   pose proof (proj1 (@plan_root f D S v _ _ Y)) as Z2.
   pose proof (proj2 (proj2 (@main_ok f q l L 0 z (nonempty f) Z1))) as V1.
   pose proof (proj2 (proj2 (@main_ok f q l L 0 u (nonempty f) Z2))) as V2.
   cbn [put] in G. assert (z=u) by congruence. subst u. eapply plan_inj;eauto.
Qed.

Lemma valid_successor i y a (Y:In y (replicas l))
 (H:In a (map port (ports l y))) : valid_address h Z i a.
Proof.
 apply in_map_iff in H as [v [<- V]]. destruct (rep_valid L _ Y) as [J K].
 destruct (connected_slot _ (ports_ok L _ Y) V) as [u [B Q]].
 pose proof (@plan_edge f D S _ _ _ J K B) as W.
 destruct u as [x|z],v as [c|r];cbn [connects] in Q;try contradiction.
 - apply group_valid;apply Q.
 - subst r. apply (@main_ok f q l L _ _ J W).
Qed.
Lemma restored_sound : sound_plan h Z.
Proof.
 constructor.
 - exists (fun _=>replicas l);intros;reflexivity.
 - destruct (finite_reg S) as [r V]. exists r;intros n a k B.
   apply reg_view in B as [e [B _]]. exact (V _ _ _ B).
 - intros i a J H B. destruct (@all_redirect _ B) as [z [Y K]].
   cbn [redirect h restore]. rewrite Y. exact K.
 - intros i y a _ Y E. exact (@valid_successor i y a Y E).
 - intros i y a _ Y B.
   destruct (rep_valid L _ Y) as [J K].
   pose proof (@plan_leaf f D S _ _ _ J K B) as E.
   pose proof (ports_ok L _ Y) as C. rewrite E in C. cbn [successors h restore].
   rewrite (row_empty C);auto.
 - intros n a k H. apply reg_view in H as [e [B ->]].
   exact (@valid_output n e k B).
 - intros n v a k j H W. apply reg_view in H as [e [B Q]],W as [u [Y J]].
   exact (@output_injective n v e u k j B Y ltac:(congruence)).
 - intros n i k H. apply reg_view in H as [[e|y] [B Q]];[|discriminate].
   cbn [put] in Q;injection Q as Q. subst i.
   destruct (@packed_res n e k B) as [z [G [I [J _]]]].
   exists z;split;auto;split;auto;lia.
Qed.
End Reconstruction.

Theorem restore_sound f q l D0 D t p m (d:nat->nat*nat) A b Z :
 sound_plan f D -> allocation f q l -> specifies f q l t -> face D0 D ->
 (forall c a,~occurs D (p c a)) ->
 (forall c a,d (p c a)=(c,a)) ->
 exact_mask D0 t p (universe (sample t)) m ->
 (forall c, In c (universe (sample t)) -> drawn (slice D0 t p c) D (A (c,b))) ->
 forms A (CutPlan.side b (universe (sample t))) Z ->
 sound_plan (CutPlan.restore f l m d) Z /\
 Reattach.budget (CutPlan.restore f l m d) Z (replicas l) /\
 (forall a,m a=true -> exists z,bind f l d a=inr z /\ In z (replicas l)).
Proof.
 intros. split;[eapply restored_sound;eauto|]. split.
 - eapply restored_budget;eauto.
 - intros a Y;eapply all_redirect;eauto.
Qed.
