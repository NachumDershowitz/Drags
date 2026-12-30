(* Soundness of all individual rows of a family of occurrence traces.
   An input landing at an occurrence automatically certifies a live
   owner. Outside addresses are checked in their own row because back
   may identify different copies of one physical context vertex. *)
From Coq Require Import List Arith Lia.
Require Import Sharing Indexed Interface Frames Draw Single Stack
 OccurrencePairing OccurrencePresent OccurrenceTrace.
Set Implicit Arguments.

Definition outside_target (f:plan) i (a:address) :=
 match a with inl _=>True | inr z=>outside f i z end.

Section Sound.
Context {D C G:graph} {B:board} {xs:list nat} {P:named} {f:plan}
 {back:nat->nat} {next:nat->nat->address}.
Variables (d:graph_ok D) (o:order_of D xs) (c:graph_ok C)
 (T:trace D C G B xs P f back next).
Let J:=OccurrencePresent.present d o.

Lemma valid_terminal i a x (H:owns_at xs back a x)
 (V:live (output G B) x) (W:outside_target f i a) :
 valid_address (single f i) J 0 a.
Proof.
 destruct a as [n|z];[|exact W].
 change (nth_error xs n=Some x) in H.
 destruct (present_at d o n H) as [X [Y R]].
 exists (unit_copy D n). split;[exact X|]. split;[exact Y|].
 destruct (bisim_step R) as [_ [K [L _]]].
 change (retained f (label (OccurrencePresent.present d o) (unit_copy D n))=true).
 rewrite L,(deletion T x K). apply output_live in V. exact (proj2 V).
Qed.
Lemma valid_landing i a x (L:landing G B xs back a x) (W:outside_target f i a) :
 valid_address (single f i) J 0 a.
Proof.
 destruct L as [u [H Z]]. exact (valid_terminal i a u H (proj1 (proj2 (bisim_step Z))) W).
Qed.
Lemma valid_root i n a k (R:register f n=Some (a,k)) (W:outside_target f i a) :
 valid_address (single f i) J 0 a.
Proof.
 destruct (register_in T _ R) as [y [Y [L K]]].
 destruct (register_out T Y) as [a' [u [Q [H Z]]]].
 rewrite L,K,R in Q. inversion Q;subst a'.
 exact (valid_terminal i a u H (proj1 (proj2 (bisim_step Z))) W).
Qed.

Theorem trace_sound
 (F:exists l:nat->list nat,forall i z,i<count f -> (outside f i z <-> In z (l i)))
 (X:forall i x,i<count f -> live C x -> outside_target f i (next i x))
 (Y:forall i x a,i<count f -> live D x -> label D x=inr a ->
                     remove_label f a=true -> outside_target f i (redirect f i a))
 (Z:forall i n a k,i<count f -> register f n=Some (a,k) -> outside_target f i a)
 (U:forall n a k,register f n=Some (a,k)->k=1)
 (I:forall n m a k j,register f n=Some (a,k)->register f m=Some (a,j)->n=m) :
 forall i,i<count f -> sound_plan (single f i) (OccurrencePresent.present d o).
Proof.
 intros i H. constructor.
 - destruct F as [l L]. exists (fun _=>l i). intros j z _. exact (L i z H).
 - exists (map (name P) (verts P)). intros n a k R.
   destruct (register_in T _ R) as [y [[Q _] [<- _]]]. now apply in_map.
 - intros j a M V W. simpl in M. assert (j=0) by lia. subst j.
   apply present_positive in V. destruct V as [x [P1 N]].
   pose proof (incoming_live d x P1) as P2.
   exact (valid_landing i (incoming_route T x H P2 N W) (Y i x a H P2 N W)).
 - intros j z a M K R. simpl in M. assert (j=0) by lia. subst j.
   destruct (outside_ok T z H K) as [P1 [_ [_ W]]].
   change (In a (successors f i z)) in R. rewrite W in R.
   apply in_map_iff in R. destruct R as [x [<- R]].
   pose proof (closed_args c _ _ P1 R) as V.
   exact (valid_landing i (context_route T x H V) (X i x H V)).
 - intros j z a _ K N. destruct (outside_ok T z H K) as [P1 [_ [L W]]].
   change (mark f i z=inr a) in N. rewrite L in N.
   change (successors f i z=nil). now rewrite W,(leaf c _ P1 N).
 - intros n a k R. split;[exact (valid_root i n R (Z _ _ _ _ H R))|].
   rewrite (U _ _ _ R). lia.
 - exact I.
 - intros n m k R. destruct (valid_root i n R (Z _ _ _ _ H R)) as [x [P1 [N W]]].
   exists x. split;[exact P1|]. split;[exact N|].
   rewrite (U _ _ _ R),(present_single P1). lia.
Qed.
End Sound.
