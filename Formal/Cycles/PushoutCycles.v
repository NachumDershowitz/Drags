From Coq Require Import List Arith Lia.
Require Import Sharing Category PushoutPaths.
Set Implicit Arguments.

(* Application to the class graph T of the cycle test.  Suffixes and
   cycles need neither a distinguished unary symbol nor a fixed port. *)
Definition sees_cycle T t := exists u d k, walk T t d u /\ walk T u (S k) u.
Lemma walk_append T t u v d k (W:walk T t d u) (V:walk T u k v) :
 walk T t (d+k) v.
Proof.
 induction V; [rewrite Nat.add_0_r;auto|]. rewrite Nat.add_succ_r. econstructor;eauto.
Qed.
Lemma unbounded T t (C:sees_cycle T t) (n:nat) : exists v, walk T t n v.
Proof.
 destruct C as [u [d [k [W V]]]].
 assert (L:exists m, n<=m /\ walk T t m u).
 { induction n as [|n [m [I J]]].
   - exists d;split;auto;lia.
   - exists (m+S k);split;[lia|eapply walk_append;eauto]. }
 destruct L as [m [I J]]. exact (prefix J I).
Qed.

(* Representatives are chosen separately for each cocone.  If class t
   has an edge to u, one of the successors of its representative has
   the value of the representative of u.  This is weaker than asking
   for a graph map from T. *)
Definition represents T P (r:nat->nat) :=
 forall t u, In u (args T t) -> exists v,
   In v (args P (r t)) /\ bisim P P (r u) v.
Lemma mate l m (R:relation) (M:Forall2 R l m) x (X:In x l) :
 exists y, In y m /\ R x y.
Proof.
 induction M;[contradiction|]. destruct X as [<-|X].
 - exists y;split;[left|];auto.
 - destruct (IHM X) as [v [I J]]. exists v;split;[right|];auto.
Qed.
Lemma trace_walk T P r (F:represents T P r) t x (B:bisim P P (r t) x)
 n u (W:walk T t n u) : exists y, walk P x n y /\ bisim P P (r u) y.
Proof.
 induction W as [X|i a b V [v [J K]] E].
 - exists x;split;[constructor;exact (proj1 (proj2 (bisim_step B)))|auto].
 - destruct (F _ _ E) as [w [U A]].
   destruct (mate (proj2 (proj2 (proj2 (bisim_step K)))) _ U) as [y [Y L]].
   exists y;split;[econstructor;eauto|eapply bisim_trans;eauto].
Qed.
Theorem reachable_cycle_obstruction ar K A B a b x H r s T t
 (OA:graph_ok A) (OB:graph_ok B) (X:live A x)
 (E:exposed ar K A B a b x H r s) (C:sees_cycle T t)
 (F:forall P p q, cocone ar K A B a b P p q ->
   exists c, represents T P c /\ bisim P P (c t) (cv p x)) :
 ~ exists P p q, weak_pushout ar K A B a b P p q.
Proof.
 eapply no_weak_pushout;[exact OA|exact OB|exact X|exact E|].
 intros P p q J n. destruct (F _ _ _ J) as [c [U V]].
 destruct (unbounded C n) as [u W].
 destruct (trace_walk U V W) as [y [Y _]]. eauto.
Qed.
