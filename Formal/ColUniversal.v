Require Export ColExpand ColLift.
Import ListNotations.
Set Implicit Arguments.

Section Extend.
Context {ar Q E c H m} (O:object ar Q) (C:classes ar Q E c)
 (Z:object ar H) (M:arrow Q H m) (R:respects E H m)
 {xs:list addr} (D:NoDup xs) (X:names_exact Q c xs).
Let P:=@expansion Q c xs.
Definition image z:=result H m (@dec xs z).
Definition lift : cmap := (image,fun j=>match j with
 | Iedge z i=>Iedge (image z) i
 | Iroot z i=>ci m (Iroot (fst (@dec xs z)) i)
 end).
Lemma at_old x (U:live Q x) : image (@entry xs x)=cv m x.
Proof. unfold image. rewrite (proj2 (orig X _ U));auto. Qed.
Lemma lift_rigid : rigid P H lift.
Proof.
 apply (@assemble P H lift (exp_ok O C D X)).
 - intros z V. exact (result_live O C Z M R (proj1 (decode D X _ V))).
 - intros z [V I]. pose proof (proj1 (decode D X _ V)) as N.
   destruct (result_op O C Z M R N (conj (proj1 (color_valid O C N)) I)) as [T J].
   split;[exact T|]. exact (eq_trans J (eq_sym (map_read O X (result H m) N))).
 - reflexivity.
 - intros z i V. destruct (root_origin D X V) as [x [U <-]].
   change (valid H (ci m (Iroot (fst (@dec xs (@entry xs x))) i)) /\
    head H (ci m (Iroot (fst (@dec xs (@entry xs x))) i))=image (@entry xs x)).
   rewrite (proj2 (orig X _ (proj1 U))), (at_old _ (proj1 U)).
   exact (conj (i_valid M _ U) (i_commute M _ U)).
Qed.
Lemma lift_arrow (L:fresh_leaves Q) : arrow P H lift.
Proof.
 destruct lift_rigid. constructor;auto. intros u v a U V T K.
 pose proof (proj1 (decode D X u U)) as B. pose proof (proj1 (decode D X v V)) as B'.
 pose proof (L _ _ a (proj1 (color_valid O C B)) (proj1 (color_valid O C B')) T K) as Y.
 eapply bisim_trans;[exact (result_bisim O C Z M R B)|].
 rewrite Y. apply bisim_sym;exact (result_bisim O C Z M R B').
Qed.
Lemma lift_same : same Q (comp lift (@insert xs)) m.
Proof.
 split;[apply at_old|]. intros [u i|u i] V.
 - change (Iedge (image (@entry xs u)) i=ci m (Iedge u i)).
   rewrite (at_old u (proj1 V));symmetry;exact (i_edge M V).
 - change (ci m (Iroot (fst (@dec xs (@entry xs u))) i)=ci m (Iroot u i)).
   rewrite (proj2 (orig X _ (proj1 V)));auto.
Qed.
End Extend.

Section Universal.
Context {ar J A ds b e Q g c}
 (O:okobjs ar J A) (C:rigid_closed J A ds b e) (F:forced ar J A ds b e)
 (M:quotient ar J A b e Q g) (S:classes ar Q (requirements J A g) c)
 {xs:list addr} (D:NoDup xs) (X:names_exact Q c xs).
Let P:=@expansion Q c xs.
Let k:=@coneof g (@insert xs).
Lemma freshQ : fresh_leaves Q.
Proof. intros x y a U V T L;exact (qfree M x y U V T L). Qed.
Lemma exp_cone : cone ar J A (given ds) P k.
Proof.
 exact (givecone C M (exp_object (qo M) S D X)
   (promotes (exp_ok (qo M) S D X) freshQ (ins_rigid (qo M) S X))
   (exp_respects (qo M) S D X (req_live M))).
Qed.
Lemma exp_generated : generated J A P k.
Proof.
 split.
 - intros z V. destruct (unpack D X z V) as [a [N ->]].
   clear V. induction N as [x U|x p i N IH B I].
   + apply seed. apply is_seed. destruct (qcover M _ U) as [[i y] [[T Y] <-]].
     exists i,y;split;auto.
   + eapply succ_from;[exact IH|exact (into_child X N B I)].
 - intros v j V. destruct (root_origin D X V) as [x [U <-]].
   apply is_hit. destruct (qroot M U) as [[i p] [[T Y] H]].
   exists i,p;split;[exact T|]. split;[exact Y|].
   exact (f_equal (ci (@insert xs)) H).
Qed.
Lemma exp_weak : weak ar J A (given ds) P k.
Proof.
 split;[exact exp_cone|]. intros H f Z.
 pose proof (fact_arrow O F M Z) as B.
 pose proof (fact_respects F M Z) as T.
 exists (@lift H (@fact J A g f) xs).
 split;[exact (lift_arrow (qo M) S (proj1 Z) B T D X freshQ)|].
 intros i I. pose proof (lift_same B X) as [L K]. pose proof (qa M _ I) as U.
 destruct (fact_same F M Z i I) as [Y V]. split.
 - intros x R. exact (eq_trans (L _ (rv U _ R)) (Y x R)).
 - intros p R. exact (eq_trans (K _ (rp U _ R)) (V p R)).
Qed.
Theorem exp_colimit : colim ar J A (given ds) P k.
Proof. exact (gen_colim exp_weak exp_generated). Qed.
End Universal.
