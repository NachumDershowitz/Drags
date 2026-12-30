(* Integer parameters for the extremal spans. *)
Require Import ColBase ColBounds.
Definition extra N d := match d with
 | 0=>0 | 1=>((N-1)*(N-1))/4 | _=>geometric d (N-2) end.
Lemma split_square n : (n*n)/4 = (n/2)*(n-n/2).
Proof.
 pose proof (Nat.div_mod n 2 ltac:(lia)) as F.
 pose proof (Nat.mod_upper_bound n 2 ltac:(lia)) as U.
 set (q:=n/2) in *. set (z:=n mod 2) in *.
 symmetry. apply Nat.div_unique with (r:=z);[lia|].
 replace (n-q) with (q+z) by lia. assert (z=0 \/ z=1) by lia.
 clearbody q z. destruct H;subst z;nia.
Qed.
Theorem maximized N d (P:0<N):exists k o, (0<d \/ k=0) /\ N=(S k+o) /\ extra N d=o*geometric d k.
Proof.
 destruct d as [|[|d]].
 - exists 0,(N-1). cbn [extra geometric];split;[right;auto|];split;lia.
 - exists (N-1-(N-1)/2),((N-1)/2). split;[left;lia|]. split;[pose proof (Nat.div_mod (N-1) 2 ltac:(lia));lia|].
   cbn [extra]. rewrite geom_unary,split_square;auto.
 - destruct N as [|[|N]];[lia| |].
   + exists 0,0. repeat split;auto.
   + exists N,1. split;[left;lia|]. split;[lia|].
     cbn [extra]. rewrite Nat.mul_1_l. replace (S (S N)-2) with N by lia;auto.
Qed.
