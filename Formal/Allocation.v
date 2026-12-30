(* The edge allocation in the cut construction.
   A replica is specified by ((frame, outside vertex), replica number).
   Each incoming port has its own batches, even when two arguments
   of the same vertex request the same input position. *)
From Coq Require Import List Arith Lia Arith.Cantor Permutation.
Require Import Sharing Indexed RootMaps Interface Frames Tests Draw Layout.
Import ListNotations.
Set Implicit Arguments.

Local Definition pack x y := to_nat (x,y).
Local Definition first n := fst (of_nat n).
Local Definition second n := snd (of_nat n).
Local Lemma fst_pack x y : first (pack x y) = x.
Proof. unfold first, pack. now rewrite cancel_of_to. Qed.
Local Lemma snd_pack x y : second (pack x y) = y.
Proof. unfold second, pack. now rewrite cancel_of_to. Qed.
Local Lemma unpack n : exists x y, n=pack x y.
Proof.
  exists (first n), (second n). unfold first, second, pack.
  rewrite <- surjective_pairing. symmetry. apply cancel_to_of.
Qed.
Local Lemma pack_eq x y u v : pack x y=pack u v <-> x=u /\ y=v.
Proof.
  split; [|intros [-> ->]; reflexivity].
  intro E. split.
  - now rewrite <- (fst_pack x y), E, fst_pack.
  - now rewrite <- (snd_pack x y), E, snd_pack.
Qed.
Local Definition batch m p i b := pack m (pack p (pack i b)).
Local Lemma unpack_batch n : exists m p i b, n = batch m p i b.
Proof.
  destruct (unpack n) as [m [t ->]].
  destruct (unpack t) as [p [u ->]].
  destruct (unpack u) as [i [b ->]]. exists m,p,i,b. reflexivity.
Qed.
Local Lemma batch_eq m p i b n a j d :
 batch m p i b = batch n a j d <-> m=n /\ p=a /\ i=j /\ b=d.
Proof. unfold batch. now rewrite !pack_eq. Qed.

Local Definition head_copy j z := pack (pack j z) 0.
Local Definition batch_layer c := first (first c).
Local Definition batch_hole c := first (second (second c)).
Local Lemma batch_data m p i b :
 batch_layer (batch m p i b) = first m /\ batch_hole (batch m p i b) = i.
Proof. unfold batch_layer, batch_hole, batch. now rewrite !snd_pack, !fst_pack. Qed.

Section PortLists.
Variable q:nat->nat.

Local Fixpoint build m r p (l:list address) : list address :=
 match l with
 | [] => []
 | inl i :: s => inl (batch m p i (r / q i)) :: build m r (S p) s
 | inr z :: s => inr (head_copy (first m) z) :: build m r (S p) s
 end.

(* A port is addressed by its index in the original list. *)
Local Lemma in_build n a i b m r p l :
 In (inl (batch n a i b)) (build m r p l) <->
 n=m /\ b=r / q i /\ exists d,a=p+d /\ nth_error l d=Some (inl i).
Proof.
  revert p. induction l as [|[j|z] s IH]; intro p.
  - split; [contradiction|intros [_ [_ [d [_ H]]]];destruct d;discriminate].
  - cbn [build In]. rewrite IH. split.
    + intros [E|[-> [-> [d [A H]]]]].
      * injection E as E. apply batch_eq in E. destruct E as [-> [-> [-> ->]]].
        split; [easy|]. split; [easy|]. exists 0. now rewrite Nat.add_0_r.
      * split;[easy|]. split; [easy|]. exists (S d). split;[lia|exact H].
    + intros [-> [-> [[|d] [A H]]]].
      * cbn in H. injection H as ->. subst a. left. now rewrite Nat.add_0_r.
      * right. split;[easy|]. split;[easy|]. exists d. split;[lia|exact H].
  - cbn [build In]. rewrite IH. split.
    + intros [E|[-> [-> [d [A H]]]]]; [discriminate|].
      split;[easy|]. split;[easy|]. exists (S d). split;[lia|exact H].
    + intros [-> [-> [[|d] [A H]]]]; [discriminate|].
      right. split;[easy|]. split;[easy|]. exists d. split;[lia|exact H].
Qed.

Local Lemma build_once (dec:forall a b:address,{a=b}+{a<>b}) c m r p l :
 In (inl c) (build m r p l) -> count_occ dec (build m r p l) (inl c)=1.
Proof.
  revert p. induction l as [|[j|z] s IH]; intro p;[contradiction| |].
  - cbn [build In count_occ]. destruct (dec _ _) as [E|N].
    + injection E as <-. intros _. f_equal. apply (proj1 (count_occ_not_In _ _ _)).
      rewrite in_build. intros [_ [_ [d [A _]]]]. lia.
    + intros [A|A];[contradiction|now apply IH].
  - cbn [build In count_occ]. destruct (dec _ _) as [E|N];[discriminate|].
    intros [A|A];[contradiction|now apply IH].
Qed.

Local Lemma pointwise (l:layout) m r p s :
 main l=head_copy -> layer l=batch_layer -> hole l=batch_hole ->
 (forall c, In (inl c) (build m r p s) -> In c (batches l)) ->
 Forall2 (connects l (first m)) s (build m r p s).
Proof.
  intros Main Layer Hole. revert p. induction s as [|[j|z] s IH]; intros p B;constructor.
  - cbn [connects]. rewrite Layer, Hole. split; [apply B;now left|apply batch_data].
  - apply IH. intros c C. apply B. now right.
  - cbn [connects]. now rewrite Main.
  - apply IH. intros c C. apply B. now right.
Qed.

End PortLists.

(* A block of consecutive replicas with a common quotient has the
   desired length. The upper end of the final block is at most M. *)
Local Lemma quotient_range b r n : 0<n ->
 (b=r/n <-> b*n<=r<b*n+n).
Proof.
  intro N. pose proof (Nat.div_mod r n ltac:(lia)) as R.
  pose proof (Nat.mod_upper_bound r n ltac:(lia)) as H.
  split; [intros ->;nia|]. intro B.
  destruct (Nat.lt_trichotomy b (r/n)) as [L|[L|L]]; nia.
Qed.
Local Lemma whole_block b r n M : 0<n -> r<M ->
 (exists k, M=k*n) -> b=r/n -> b*n+n<=M.
Proof. intros N R [k E] B. apply quotient_range in B;[|exact N]. assert (b<k) by nia. nia. Qed.


Section Replication.
Variables (f:plan) (q:nat->nat) (M:nat) (out:nat->list nat).
Hypothesis out_spec:forall j z,j<count f -> (outside f j z <-> In z (out j)).
Hypothesis pos:0<M.
Hypothesis divisible: forall j z i, j<count f -> outside f j z ->
 In (inl i) (successors f j z) -> 0<q i /\ exists k,M=k*q i.

Local Definition cells :=
 flat_map (fun j=>map (pack j) (out j)) (seq 0 (count f)).
Local Definition copies :=
 nodup Nat.eq_dec (flat_map (fun m=>map (pack m) (seq 0 M)) cells).
Local Definition row y := first (first y).
Local Definition src y := second (first y).
Local Definition args_at m := successors f (first m) (second m).
Local Definition wires y :=
 build q (first y) (second y) 0 (args_at (first y)).
Local Definition lefts (a:address) := match a with inl c=>[c]|inr _=>[] end.
Local Definition cuts :=
 nodup Nat.eq_dec (flat_map lefts (flat_map wires copies)).
Local Definition arrangement :=
 {| replicas:=copies; level:=row; origin:=src; main:=head_copy;
    ports:=wires; batches:=cuts; layer:=batch_layer; hole:=batch_hole |}.

Local Lemma cells_spec m : In m cells <-> first m < count f /\ outside f (first m) (second m).
Proof.
  unfold cells. rewrite in_flat_map. split.
  - intros [j [J H]]. apply in_map_iff in H. destruct H as [z [<- Z]].
    rewrite fst_pack,snd_pack. apply in_seq in J. split;[lia|].
    now apply out_spec;[lia|].
  - destruct (unpack m) as [j [z ->]]. rewrite fst_pack,snd_pack. intros [J Z].
    exists j. split;[apply in_seq;lia|]. apply in_map. now apply out_spec.
Qed.
Local Lemma copies_spec m r : In (pack m r) copies <-> In m cells /\ r<M.
Proof.
  unfold copies. rewrite nodup_In, in_flat_map. split.
  - intros [a [A H]]. apply in_map_iff in H. destruct H as [n [E N]].
    apply pack_eq in E. destruct E as [<- <-]. split;[assumption|apply in_seq in N;lia].
  - intros [A N]. exists m. split; [assumption|apply in_map,in_seq;lia].
Qed.
Local Lemma wires_spec n a i b m r :
 In (inl (batch n a i b)) (wires (pack m r)) <->
 n=m /\ b=r / q i /\ nth_error (args_at m) a=Some (inl i).
Proof.
  unfold wires. rewrite fst_pack, snd_pack, in_build. cbn [Nat.add]. 
  split.
  - intros [A [B [d [-> H]]]]. auto.
  - intros [A [B H]]. split;[assumption|]. split;[assumption|]. now exists a.
Qed.
Local Lemma cuts_spec c : In c cuts <-> exists y,In y copies /\ In (inl c) (wires y).
Proof.
  rewrite <- in_flat_map. unfold cuts. rewrite nodup_In,in_flat_map. split.
  - intros [[d|z] [A B]];[|contradiction]. destruct B as [<-|[]]. exact A.
  - intro A. exists (inl c). split; [assumption|now left].
Qed.
Local Lemma batch_spec m a i b : In (batch m a i b) cuts ->
 In m cells /\ nth_error (args_at m) a=Some (inl i) /\
 0<q i /\ b*q i+q i<=M.
Proof.
  rewrite cuts_spec. intros [y [Y E]].
  destruct (unpack y) as [u [r ->]]. rewrite copies_spec in Y.
  rewrite wires_spec in E. destruct E as [<- [B N]]. destruct Y as [V R].
  split;[assumption|]. split;[assumption|]. apply cells_spec in V. destruct V as [J Z].
  destruct (@divisible _ _ _ J Z (nth_error_In _ _ N)) as [Q K].
  split;[assumption|]. eapply whole_block;eassumption.
Qed.

Section Counting.
Variable dec:forall a b:address,{a=b}+{a<>b}.
Local Definition carries c y := if in_dec dec (inl c) (wires y) then true else false.
Local Lemma carries_spec c y : carries c y=true <-> In (inl c) (wires y).
Proof. unfold carries. destruct (in_dec _ _ _); intuition discriminate. Qed.

Local Lemma count_wires c ys :
 count_occ dec (flat_map wires ys) (inl c) = length (filter (carries c) ys).
Proof.
  induction ys as [|y ys IH];[reflexivity|].
  cbn [flat_map filter]. rewrite count_occ_app,IH. unfold carries at 2.
  destruct (in_dec dec (inl c) (wires y)) as [E|E].
  - unfold wires at 1. rewrite (@build_once q dec _ _ _ _ _ E). reflexivity.
  - rewrite (proj1 (count_occ_not_In dec _ _) E). reflexivity.
Qed.

Local Lemma carries_range m a i b : In (batch m a i b) cuts ->
 Permutation (filter (carries (batch m a i b)) copies)
             (map (pack m) (seq (b*q i) (q i))).
Proof.
  intro B. destruct (batch_spec _ _ _ _ B) as [V [N [Q U]]].
  apply NoDup_Permutation.
  - apply NoDup_filter. unfold copies. apply NoDup_nodup.
  - apply nd_image; [apply seq_NoDup|]. intros u v _ _ E. now apply pack_eq in E; destruct E.
  - intro y. destruct (unpack y) as [u [r ->]].
    rewrite filter_In, carries_spec, copies_spec, wires_spec, in_map_iff.
    split.
    + intros [[_ R] [<- [E _]]]. exists r. split; [reflexivity|].
      apply in_seq. now apply quotient_range.
    + intros [d [E D]]. apply pack_eq in E. destruct E as [<- <-].
      apply in_seq in D. split;[split;[exact V|lia]|].
      split;[reflexivity|]. split; [now apply quotient_range|exact N].
Qed.
Local Lemma exact_batch_size c : In c cuts ->
 count_occ dec (flat_map wires copies) (inl c)=q (batch_hole c).
Proof.
  destruct (unpack_batch c) as [m [a [i [b ->]]]]. intro B.
  rewrite count_wires, (Permutation_length (carries_range _ _ _ _ B)).
  now rewrite length_map, length_seq, (proj2 (batch_data m a i b)).
Qed.
End Counting.

Local Lemma arrangement_ok : allocation f q arrangement.
Proof.
  constructor; cbn [arrangement replicas level origin main ports batches layer hole].
  - unfold copies. apply NoDup_nodup.
  - unfold cuts. apply NoDup_nodup.
  - intros y. destruct (unpack y) as [m [r ->]]. unfold row,src.
    rewrite copies_spec, fst_pack, cells_spec. tauto.
  - intros j z J Z. unfold head_copy,row,src.
    rewrite copies_spec,cells_spec,!fst_pack,!snd_pack. auto.
  - intros y Y. apply pointwise;[easy|easy|easy|].
    intros c C. cbn [arrangement batches]. apply cuts_spec. now exists y.
  - intros c. destruct (unpack_batch c) as [m [a [i [b ->]]]]. intro B.
    destruct (batch_data m a i b) as [L H]. rewrite L,H.
    destruct (batch_spec _ _ _ _ B) as [V [N _]]. apply cells_spec in V.
    split;[tauto|]. exists (second m). split;[tauto|]. eapply nth_error_In. exact N.
  - apply exact_batch_size.
Qed.
End Replication.

Theorem allocate : allocates.
Proof.
  intros f D q S G.
  destruct (finite_out S) as [out O].
  set (names := map (name D) (RootMaps.support D)).
  assert (P:forall i, In i names -> 0<q i).
  { intros i I. unfold names in I. apply in_map_iff in I.
    destruct I as [x [<- X]]. apply support_ok in X. exact (proj1 (G x X)). }
  destruct (cut_groups q names P) as [M [Mpos K]].
  exists (arrangement f q M out). apply arrangement_ok; [exact O|exact Mpos|].
  intros j z i J Z I.
  pose proof (@plan_edge f D S j z (inl i) J Z I) as V.
  destruct V as [x [X [N _]]].
  assert (T:In i names).
  { subst i. unfold names. apply in_map,support_ok. exact X. }
  split; [now apply P|]. destruct (K i T) as [k [_ E]]. now exists k.
Qed.
