(* Coherence for Lemma 87. Joining two completed stages differs from
   joining independent coherent boards on the original graph. The second
   stage here is coherent on the actual output of the first. *)
From Coq Require Import List Arith Bool.
Require Import Wiring Sharing Sums Product.
Import ListNotations.
Set Implicit Arguments.

Lemma transfer_bisim D E D' E' (P:component D D') (Q:component E E') x y :
 bisim D E x y -> bisim D' E' x y.
Proof.
 intro B. exists (bisim D E). split;auto.
 intros u v C. destruct (bisim_step C) as [X [Y [L M]]].
 destruct (P u X) as [U [I J]],(Q v Y) as [V [K N]].
 rewrite <- I,<- K,<- J,<- N. auto.
Qed.
Lemma exact_component D E (A:same_data D E) : component D E.
Proof.
 intros x X. destruct A as [U V]. destruct (V x X) as [L [J R]].
 split;[apply U;auto|auto].
Qed.
Theorem bisim_same D E D' E' (P:same_data D D') (Q:same_data E E') x y :
 bisim D E x y <-> bisim D' E' x y.
Proof.
 split; apply transfer_bisim; apply exact_component;auto using data_sym.
Qed.

(* Coherence is unchanged by replacing a board by another valid board
   with the same final resolutions, even on a different enumeration. *)
Lemma transfer_coherent G D W V
 (g:same_data G D) (o:same_data (output G W) (output D V))
 (a:chain_ok G W) (b:chain_ok D V)
 (z:forall x,resolve G W x=resolve D V x) :
 coherent G W -> coherent D V.
Proof.
 assert (K:forall x,keep W x=keep V x).
 { intro x. apply equal_booleans. rewrite !Sharing.keep_iff,(rho_iff x a),(rho_iff x b).
   unfold resolve in z. rewrite z. tauto. }
 intros [F M]. split; intros x y X Y L.
 - rewrite <- !K. apply F;try (apply (proj1 g);auto).
   rewrite (proj1 (proj2 g _ (proj2 (proj1 g _) X))),
           (proj1 (proj2 g _ (proj2 (proj1 g _) Y)));auto.
 - rewrite <- !K,<- !z. intros U V0. apply (proj1 (bisim_same o o _ _)).
   apply M;auto;try (apply (proj1 g);auto).
   rewrite (proj1 (proj2 g _ (proj2 (proj1 g _) X))),
           (proj1 (proj2 g _ (proj2 (proj1 g _) Y)));auto.
Qed.
Theorem coherent_by_resolution ar G W V (g:Good ar G)
 (a:chain_ok G W) (b:chain_ok G V)
 (z:forall x,resolve G W x=resolve G V x) :
 coherent G W -> coherent G V.
Proof.
 exact (transfer_coherent (data_refl G)
    (data_same (resolution_determines_output g a b z)) a b z).
Qed.
Lemma resolve_same D G W (a:chain_ok D W) (b:chain_ok G W) x :
 resolve D W x=resolve G W x.
Proof. apply terminal_unique;auto using resolves,terminal. Qed.
Theorem reindex_coherent ar G D W (g:Good ar G) (d:Good ar D)
 (S:same_data G D) (a:valid G W) (A:coherent G W) :
 valid D W /\ coherent D W /\ same_data (output G W) (output D W) /\
 (forall x,resolve G W x=resolve D W x).
Proof.
 pose proof (data_valid g d S a) as b.
 pose proof (data_output g d S a b) as U.
 pose proof (resolve_same (proj1 a) (proj1 b)) as J.
 split;auto. split;[exact (transfer_coherent S U (proj1 a) (proj1 b) J A)|auto].
Qed.

(* Joining two full consecutive domains. *)
Lemma join_full G A B (F:full G A) (K:full (output G A) B) :
 full G (Wiring.join A B).
Proof.
 intros x y X Y L. pose proof (F x y X Y L) as I.
 unfold keep,Wiring.keep,Wiring.join in *.
 destruct (A x) eqn:U,(A y) eqn:V;try congruence.
 exact (K x y (proj2 (wire_live G A x) (conj X U))
              (proj2 (wire_live G A y) (conj Y V)) L).
Qed.
Theorem coherent_join ar G A B (g:Good ar G)
 (a:valid G A) (b:valid (output G A) B)
 (c:coherent G A) (d:coherent (output G A) B) :
 coherent G (Wiring.join A B).
Proof.
 destruct (converse_staging g a b) as [v [S Z]].
 split;[exact (join_full (proj1 c) (proj1 d))|].
 intros x y X Y L M N. apply (proj1 (bisim_same (data_same S) (data_same S) _ _)).
 unfold resolve. rewrite !Z. apply (Lemma47_coherent d). apply (Lemma47_coherent c).
 apply Wiring.keep_iff in M. destruct M as [t U].
 destruct (proj1 (proj2 (typed (proj1 v) x U))) as [l H].
 apply (sprouts_match (wf_from_signature g) (wf_from_signature g) x y (a:=l));auto.
 now rewrite <- L.
Qed.

(* Staging any subset first. The residual board binds precisely those
   original origins that survive the first stage. *)
Lemma keep_surviving G H R W (C:contracts G H R W) x :
 H x=None -> keep R x=keep W x.
Proof.
 intro N. apply equal_booleans. rewrite !Sharing.keep_iff,(surviving_b C x). tauto.
Qed.
Lemma residual_full G H R W (C:contracts G H R W) (f:full G W) :
 full (output G H) R.
Proof.
 intros x y X Y L. apply wire_live in X,Y. destruct X as [X U],Y as [Y V].
 rewrite (keep_surviving C x U),(keep_surviving C y V). apply f;auto.
Qed.
Lemma residual_resolve G H R W (v:chain_ok G W) (C:contracts G H R W) x :
 H x=None -> resolve (output G H) R x=resolve G W x.
Proof.
 intro N. unfold resolve. rewrite (compose_resolution v C x),(unchanged G H x N).
 reflexivity.
Qed.
Theorem coherent_residual ar G H R W (g:Good ar G) (v:chain_ok G W)
 (C:contracts G H R W) (c:coherent G W) : coherent (output G H) R.
Proof.
 pose proof (data_sym (data_same (staged_result g v C))) as S.
 split;[exact (residual_full C (proj1 c))|].
 intros x y X Y L. apply wire_live in X,Y. destruct X as [X U],Y as [Y V].
 rewrite (keep_surviving C x U),(keep_surviving C y V).
 rewrite (residual_resolve v C x U),(residual_resolve v C y V).
 intros P Q. exact (proj1 (bisim_same S S _ _) (proj2 c x y X Y L P Q)).
Qed.

(* Compare the original two stages with any new first stage H. *)
Theorem lemma87_coherent_stages ar G A B H (g:Good ar G)
 (a:valid G A) (b:valid (output G A) B)
 (c:coherent G A) (d:coherent (output G A) B)
 (U:sub H (Wiring.join A B)) :
 let W:=Wiring.join A B in
 let R:=transport G H W in
 valid G W /\ coherent G W /\ valid G H /\
 valid (output G H) R /\ coherent (output G H) R /\
 same_data (output (output G A) B) (output (output G H) R) /\
 (forall x,resolve (output G A) B (resolve G A x)=resolve (output G H) R (resolve G H x)) /\
 (forall x y,bisim G G x y ->
    bisim (output (output G A) B) (output (output G H) R)
     (resolve (output G A) B (resolve G A x)) (resolve (output G H) R (resolve G H y))).
Proof.
 intros W R. destruct (converse_staging g a b) as [v [L M]].
 pose proof (coherent_join g a b c d) as C.
 destruct (staging g v U) as [h [r [P Q]]].
 split;[exact v|]. split;[exact C|]. split;[exact h|]. split;[exact r|].
 split;[exact (coherent_residual g (proj1 v) (transport_contracts G U) C)|].
 split;[exact (data_trans (data_same L) (data_sym (data_same P)))|].
 split.
 - intros x. exact (eq_trans (eq_sym (M x)) (Q x)).
 - intros x y K. unfold resolve,output,R,W. rewrite <- (M x),<- (Q y).
   apply (proj2 (bisim_same (data_same L) (data_same P) _ _)).
   exact (Lemma47_coherent C K).
Qed.

(* Add the outer context before joining. Freshness is needed only for
   labels actually bound in the inner board. *)
Definition fresh_for P W E := forall x y,live P x -> dead W x -> live E y ->
 label P x<>label E y.
Lemma full_at_sum P E S W (U:union P E S) (w:legal P W) (N:fresh_for P W E)
 (c:full P W) : full S W.
Proof.
 destruct U as [A [B L]].
 assert (K:forall x y,live S x -> live S y -> label S x=label S y ->
                       keep W x=false -> keep W y=false).
 { intros x y X Y J D. pose proof D as M. apply Wiring.keep_iff in M.
   destruct M as [v V]. destruct (w _ _ V) as [T _].
   rewrite <- (proj1 (proj2 (A x T))) in J. apply L in Y.
   destruct Y as [Y|Y].
   - rewrite <- (proj1 (proj2 (A y Y))) in J. now rewrite <- (c x y T Y J).
   - exfalso. apply (N x y T (ex_intro _ v V) Y).
     rewrite (proj1 (proj2 (B y Y)));auto. }
 intros x y X Y J. pose proof (K x y X Y J). pose proof (K y x Y X (eq_sym J)).
 destruct (keep W x),(keep W y);intuition discriminate.
Qed.
Theorem coherent_extend ar P E S T A (p:Good ar P) (e:Good ar E)
 (s:Good ar S) (t:Good ar T) (U:union P E S) (J:union (output P A) E T)
 (D:avoids A E) (N:fresh_for P A E) (a:valid P A) (c:coherent P A) :
 valid S A /\ coherent S A /\ same_data (output S A) T.
Proof.
 destruct (wire_extend p e s t U D a J) as [v Z].
 split;auto. split;[|auto]. split;[exact (full_at_sum U (typed (proj1 a)) N (proj1 c))|].
 intros x y X Y L M K.
 assert (origin:forall z,keep A z=false -> live P z).
 { intros z F. apply Wiring.keep_iff in F. destruct F as [u F]. exact (proj1 (typed (proj1 a) z F)). }
 pose proof (origin x M) as X'. pose proof (origin y K) as Y'.
 pose proof (part_core (wire_part p s (proj1 U) a v)) as I.
 rewrite <- !(resolve_same (proj1 a) (proj1 v)).
 apply (transfer_bisim I I). apply (proj2 c);auto.
 rewrite (proj1 (proj2 (proj1 U x X'))),(proj1 (proj2 (proj1 U y Y'))). auto.
Qed.

(* The outer stage may be supplied on a separately enumerated sum T. *)
Theorem lemma87_restage ar P E S T A B H (p:Good ar P) (e:Good ar E)
 (s:Good ar S) (t:Good ar T) (U:union P E S) (J:union (output P A) E T)
 (D:avoids A E) (N:fresh_for P A E)
 (a:valid P A) (c:coherent P A) (b:valid T B) (d:coherent T B)
 (u:sub H (Wiring.join A B)) :
 let W:=Wiring.join A B in let R:=transport S H W in
 valid S W /\ coherent S W /\ valid S H /\
 valid (output S H) R /\ coherent (output S H) R /\
 same_data (output T B) (output (output S H) R) /\
 (forall x,resolve T B (resolve P A x)=resolve (output S H) R (resolve S H x)).
Proof.
 intros W R. destruct (coherent_extend p e s t U J D N a c) as [a' [c' M]].
 destruct (reindex_coherent t (output_good s a') (data_sym M) b d)
   as [b' [d' [K Z]]].
 destruct (lemma87_coherent_stages s a' b' c' d' u)
   as [v [w [h [r [f [L [Q _]]]]]]].
 split;[exact v|]. split;[exact w|]. split;[exact h|].
 split;[exact r|]. split;[exact f|]. split;[exact (data_trans K L)|].
 intro x. rewrite Z,(resolve_same (proj1 a) (proj1 a') x). exact (Q x).
Qed.
