(* Closed equations: raw conversions with no guarded variables, and the
   semantics of a finite sum of closed test copies. *)
From Coq Require Import List Arith Bool Lia.
Require Import Sharing Indexed Interface RootMaps Frames Draw ChurchRosser BoundNames
 Protocol Tests CutPlan Comparisons Occurrence89 OccurrenceCalculus FullCalculus FullRewriting
 OccurrenceNumbers RootOrbit RootViews TestUpgradeWitness TestUpgradeMain.
Import ListNotations.
Set Implicit Arguments.

Definition closed (D:named) := forall x,live D x -> exists b,label D x=inl b.
Lemma no_positive D (C:closed D) a : ~positive D a.
Proof.
 intros [x [X H]]. destruct (C x (incoming_live (well D) x X)). congruence.
Qed.

Lemma erase_mask A m L R D E :
 acting A m L R D E -> acting A inactive L R D E.
Proof.
 unfold acting. induction 1 as [m L R D E H
   |m L R D E U P Q G IH Z F B T
   |m r L R D E h G IH J V W
   |L R D E X Y f zs G IH C F T B H J].
 - apply physical. destruct H as [m L R C G H B V a b use TL TR O N d l e u p s q t f g I J W|X Y F].
   + eapply (@apply_board A false inactive L R C G H B V a b use TL TR O N d l e u p s q t f g I J).
     intros x E0;discriminate.
   + discriminate.
 - exact (beside IH (fun _ _ _ _=>eq_refl) F B T).
 - exact (variables inactive h G J V (fun _ _=>eq_refl)).
 - exact (ports G C F T B H J).
Qed.
Lemma neutral (D:named) : free inactive D.
Proof. intros x a U X;reflexivity. Qed.
Lemma empty_travel A D E :
 convert (rewrite A) D E -> travel (acting A) (instance A) inactive D E.
Proof.
 assert (L:forall X Y,rewrite A X Y -> travel (acting A) (instance A) inactive X Y).
 { intros X Y [F|[l [r [P [Q [I [[m G] [R S]]]]]]]].
   - exact (travel_index _ _ (neutral X) F).
   - eapply travel_join;[exact (travel_index _ _ (neutral X) (rename_index R))|].
     eapply travel_join;[|exact (travel_index _ _ (neutral Q) (named_sym (rename_index S)))].
     apply travel_link;[apply neutral|apply neutral|right].
     exists l,r. split;[exact I|exact (erase_mask G)]. }
 induction 1;[apply travel_index;[apply neutral|apply named_refl]|].
 eapply travel_join;[|exact IHpath]. destruct H;[|apply travel_reverse];apply L;auto.
Qed.
Lemma mask_empty A D E m (K:forall x,m x=false) :
 convert (rewrite A) D E -> travel (acting A) (instance A) m D E.
Proof.
 intro H. eapply (@clean (acting A) (stages_local A false) (instance A) (@instance_variants A)
          inactive m [] D E);[| | |exact (empty_travel H)].
 - intros x T. rewrite K in T;discriminate.
 - intros x T;discriminate.
 - intros x T;rewrite K in T;discriminate.
Qed.
Lemma raw_conversion A D E m :
 travel (acting A) (instance A) m D E -> convert (rewrite A) D E.
Proof.
 intros [_ [_ K]].
 assert (L:forall P Q, Occurrence89.link (acting A) (instance A) m P Q -> convert (rewrite A) P Q).
 { intros P Q [F|G];[apply one_step;left;left;exact F|exact (direct_conversion G)]. }
 induction K;[constructor|]. eapply chain;[|exact IHK]. destruct H as [[_ [_ R]]|[_ [_ R]]];
 [|apply conv_sym];apply L;auto.
Qed.
Lemma numbered_conversion A (p:perm) X Y :
 convert (rewrite A) X Y -> convert (rewrite A) (num p X) (num p Y).
Proof. induction 1;[constructor|]. eapply go;[|exact IHpath]. destruct H;[left|right];apply num_step;auto. Qed.

Definition holds (D:named) n := exists x,rooted D x /\ name D x=n.
Definition claim (t:trial) (l:list nat) c n := In c l /\ reserve t c=Some (n,1).
Definition extra (D:named) z i c n := (holds D n /\ n=c) \/ (c=z /\ n=i).

Record depicts (D:named) (R:nat->nat->Prop) (P:named) : Prop := {
 values : equal_values D P;
 outgoing : forall x, rooted P x -> roots P x=1 /\ exists n, R (name P x) n;
 realizes : forall c n, R c n -> exists y,rooted P y /\ name P y=c /\ bisim D P (seek D n) y
}.

Section Copies.
Context {D E K:named} {t:trial} {p:nat->nat->nat} {c:nat}.
Variable C:closed D.
Variable B:closed E.
Variable F:face D E.
Variable T:Tests.family D (fun _=>1) t.
Variable S:singles D.
Variable U:In c (universe (sample t)).
Variable G0:drawn (slice D t p c) E K.

Lemma reserved_single n j : reserve t c=Some(n,j) -> j=1.
Proof.
 intro R. pose proof (permitted T c U) as H. unfold allowed in H. rewrite R in H.
 destruct H as [_ [x [X [_ H]]]]. rewrite (S X) in H;lia.
Qed.
Lemma copy_shape : depicts E (claim t [c]) K.
Proof.
 destruct G0 as [h [G _]].
 assert (P:forall i z,~outside (slice D t p c) i z).
 { intros i z [_ [Z _]]. exact (no_positive C Z). }
 assert (L:forall x,live E x -> retained (slice D t p c) (label E x)=true).
 { intros x X. destruct (B x X) as [b ->];reflexivity. }
 assert (R:simulation E K (fun x y=>live E x /\ y=copy h 0 x)).
 { intros x y [X ->]. destruct (inside_data G x (Nat.lt_0_succ 0) X (L _ X)) as [K0 [N A]].
   split;auto. split;auto. split;[auto|]. rewrite A.
   assert (H:forall z,In z (args E x) -> live E z) by (intros;eapply closed_args;[apply well|exact X|auto]).
   revert H. generalize (args E x). intros l. induction l as [|z l IH];cbn [map];intro H;constructor.
   - split;[apply H;now left|]. unfold route. destruct (B z (H _ (or_introl eq_refl))) as [b ->]. reflexivity.
   - apply IH;intros;apply H;now right. }
 assert (V:forall x,live E x -> bisim E K x (copy h 0 x)).
 { intros x X. eexists. split;[exact R|]. split;auto. }
 constructor.
 - split;[intros x X;exists (copy h 0 x);auto|].
   intros y Y. destruct (exhaustive G y Y) as [i [I [[x [X [_ <-]]]|[z [Z _]]]]].
   + cbn [count slice] in I. assert (i=0) by lia. subst i. exists x;exact (V x X).
   + exact (False_rect _ (P i z Z)).
 - intros y Y. destruct (root_out G Y) as [a [H _]].
   cbn [register slice] in H. destruct (Nat.eq_dec (name K y) c) as [N|N];[|discriminate].
   destruct (reserve t c) as [[n j]|] eqn:J;[|discriminate].
   pose proof (reserved_single J) as M. cbn in H. inversion H;subst.
   split;[auto|]. exists n. unfold claim. split;[now left|auto].
 - intros u n [[<-|[]] J].
   assert (K0:register (slice D t p c) c=Some (inl n,1)).
   { cbn [register slice]. destruct (Nat.eq_dec c c);[now rewrite J|contradiction]. }
   destruct (root_in G c K0) as [[x [X [<- _]]] [Y [N _]]].
   exists (locate h 0 (inl (name E x))). split;auto. split;auto.
   cbn [locate]. rewrite (owner_ok G X),(lookup _ X). apply V, X.
Qed.
End Copies.


Section Assemble.
Context {D:named} {t:trial} {A:piece->named} {b:bool} {l:list nat}.
Variable K:forall c, In c l -> depicts D (claim t [c]) (A (c,b)).
Local Lemma one_to_many c P (J:In c l) (V:depicts D (claim t l) P) :
 provides (A (c,b)) P.
Proof.
 pose proof (K c J) as C.
 split.
 - intros x X. destruct (proj2 (values C) _ X) as [z H].
   destruct (proj1 (values V) z (proj1 (bisim_step H))) as [y Y].
   exists y. exact (bisim_trans (bisim_sym H) Y).
 - intros x X. destruct (outgoing C X) as [U [n [[W|[]] T]]].
   destruct (realizes C (name (A (c,b)) x) n (conj (or_introl W) T)) as [z [Z [N Y]]].
   assert (z=x) by exact (distinct _ Z X N). subst z.
   destruct (realizes V (name (A (c,b)) x) n (conj (eq_ind c (fun k=>In k l) J _ W) T))
     as [y [R [M B]]].
   exists y. split.
   + unfold mates. rewrite U, (proj1 (outgoing V R)). auto.
   + exact (bisim_trans (bisim_sym Y) B).
Qed.
Theorem depict_forms P (E:exists c,In c l) :
 depicts D (claim t l) P -> forms A (CutPlan.side b l) P.
Proof.
 intro V. split.
 - intros j J. apply in_map_iff in J as [c [<- T]]. exact (one_to_many c T V).
 - split.
   + intros y Y. destruct E as [c J]. destruct (proj2 (values V) _ Y) as [z H].
     destruct (proj1 (values (K c J)) z (proj1 (bisim_step H))) as [x X].
     exists (c,b), x. split;[exact (in_map (fun j=>(j,b)) l c J)|exact (bisim_trans (bisim_sym X) H)].
   + intros y Y. destruct (outgoing V Y) as [U [n [J T]]].
     pose proof (K _ J) as C.
     destruct (realizes C (name P y) n (conj (or_introl eq_refl) T)) as [x [X [N B]]].
     exists (name P y,b),x. split;[exact (in_map (fun j=>(j,b)) l _ J)|].
     unfold mates. rewrite U,(proj1 (outgoing C X));auto.
Qed.
Theorem forms_depict P (E:exists c,In c l) :
 forms A (CutPlan.side b l) P -> depicts D (claim t l) P.
Proof.
 intros [U [V W]]. constructor.
 - split.
   + intros x X. destruct E as [c J]. destruct (proj1 (values (K c J)) x X) as [z Z].
     destruct (proj1 (U _ (in_map (fun j=>(j,b)) l c J)) _ (proj1 (proj2 (bisim_step Z))))
       as [y Y]. exists y;exact (bisim_trans Z Y).
   + intros y Y. destruct (V y Y) as [j [x [J B]]].
     apply in_map_iff in J as [c [<- H]].
     destruct (proj2 (values (K c H)) x (proj1 (bisim_step B))) as [z Z].
     exists z. exact (bisim_trans Z B).
 - intros y Y. destruct (W y Y) as [j [x [J [X [_ [N R]]]]]].
   apply in_map_iff in J as [c [<- H]]. rewrite <-R,<-N.
   destruct (outgoing (K c H) X) as [B [n [[L|[]] T]]].
   split;auto. exists n. unfold claim;split;[now rewrite <-L|auto].
 - intros c n [H T].
   destruct (realizes (K c H) c n (conj (or_introl eq_refl) T)) as [x [X [N B]]].
   destruct (proj2 (U _ (in_map (fun j=>(j,b)) l c H)) x X) as [y [[_ [Y [M R]]] P0]].
   exists y. split;auto. split;[congruence|exact (bisim_trans B P0)].
Qed.
End Assemble.

Lemma depicts_number D R (S:nat->nat->Prop) (p:perm) X :
 depicts D R X -> (forall c n,R c n <-> S (p c) n) -> depicts D S (num p X).
Proof.
 intros U F. constructor;[exact (values U)| |].
 - intros x H. destruct (outgoing U H) as [B [n J]]. split;auto. exists n;apply F;auto.
 - intros c n H. rewrite <-(forth p c) in H |- *. apply F in H.
   destruct (realizes U _ _ H) as [y [Y [N K]]]. exists y. split;auto. split;[exact (f_equal (fn p) N)|auto].
Qed.
Lemma depicts_self D (S:singles D) :
 depicts D (fun c n=>holds D n /\ n=c) D.
Proof.
 constructor;[exact (proj1 (named_refl D))| |].
 - intros x X. split;[exact (S _ X)|]. exists (name D x). split;[now exists x|auto].
 - intros c n [[x [X <-]] <-]. exists x. split;auto. split;auto.
   rewrite (lookup _ X). apply bisim_refl;[apply well|apply X].
Qed.


Lemma root_agreement D E (F:face D E) n : holds D n <-> holds E n.
Proof.
 split;intros [x [X N]].
 - destruct (proj1 (proj1 F) x X) as [y [_ [Y [M _]]]].
   exists y;split;auto;congruence.
 - destruct (proj2 (proj1 F) x X) as [y [Y [_ [M _]]]].
   exists y;split;auto;congruence.
Qed.
Lemma other_singles D E (F:face D E) (S:singles D) : singles E.
Proof.
 intros y Y. destruct (proj2 (proj1 F) y Y) as [x [X [_ [_ R]]]]. now rewrite <-R, (S _ X).
Qed.
Lemma point D (C:closed D) t (F:Tests.family D (fun _=>1) t) n :
 In n (pos (sample t)) <-> holds D n.
Proof.
 rewrite (position_set F). split.
 - intros [x [X [N _]]]. exists x;auto.
 - intros [x [X N]]. exists x;split;auto. split;auto.
   destruct (C x (proj1 X)) as [b ->];auto.
Qed.
Lemma hit_reserve D t (C:closed D) (T:Tests.family D (fun _=>1) t)
 (S:singles D) w (W:chosen (sample t) w) i (I:In i (pos (sample t))) :
 reserve t (w i)=Some(i,1).
Proof.
 destruct (W i I) as [U H]. apply (proj1 (cover_test T _ _ U I)) in H.
 destruct H as [[j K]|[a [_ [B _]]]].
 - now rewrite (reserved_single T S U K) in K.
 - exact (False_rect _ (no_positive C B)).
Qed.

Lemma matched_slots (p:perm) L (w:nat->nat) :
 map p L=map w L -> forall i,In i L -> p i=w i.
Proof.
 induction L as [|a L IH];cbn;[tauto|]. intros H i [<-|J];injection H as A B;auto.
Qed.
Section SlotProjection.
Context {D:named} {t:trial} {w:nat->nat} {a:nat}.
Variable C:closed D.
Variable T:Tests.family D (fun _=>1) t.
Variable S:singles D.
Variable W:chosen (sample t) w.
Variable A:In a (universe (sample t)).
Let l:=slots (sample t) w a.
Let P:=pos (sample t).

Local Lemma rel_slots c n :
 claim t l c n <-> (holds D n /\ w n=c) \/ (c=a /\ reserve t a=Some(n,1)).
Proof.
 unfold l,claim. rewrite slots_member.
 split.
 - intros [[->|[i [I <-]]] H];[auto|].
   rewrite (hit_reserve C T S W i I) in H. injection H as ->. left.
   split;[now apply (point C T)|auto].
 - intros [[X <-]|[-> H]];[|auto]. apply (point C T) in X.
   split;[right;now exists n|exact (hit_reserve C T S W n X)].
Qed.
Theorem closed_slots :
 (exists p:perm,forall c n, (holds D n /\ n=c) <-> claim t l (p c) n) \/
 (exists i,holds D i /\ forall z,~holds D z -> exists p:perm,
      forall c n, extra D z i c n <-> claim t l (p c) n).
Proof.
 assert (Q:NoDup P) by exact (distinct_positions T).
 assert (N:NoDup (map w P)).
 { apply nd_image;auto. intros x y X Y H.
   pose proof (hit_reserve C T S W x X) as G. rewrite H, (hit_reserve C T S W y Y) in G.
   congruence. }
 destruct (@pair_names P (map w P) Q N (eq_sym (length_map w P))) as [p J].
 assert (K:forall n,holds D n -> p n=w n) by
   (intros n H;apply (matched_slots p P w J);now apply (point C T)).
 assert (Base:(forall n,reserve t a=Some(n,1) -> holds D n /\ w n=a) ->
       exists p:perm,forall c n, (holds D n /\ n=c) <-> claim t l (p c) n).
 { intro B. exists p. intros c n. rewrite rel_slots. split.
   - intros [H <-];left;split;[auto|symmetry;now apply K].
   - intros [[H Y]|[U R]].
     + split;[auto|apply (inject p);now rewrite (K n H)].
     + destruct (B _ R) as [H Y]. split;[auto|]. apply (inject p). now rewrite U,(K n H). }
 destruct (reserve t a) as [[i k]|] eqn:R.
 - pose proof (reserved_single T S A R) as U. subst k.
   destruct (in_dec Nat.eq_dec a (map w P)) as [M|M].
   + left;apply Base. intros n H. injection H as <-.
     apply in_map_iff in M as [j [Y X]]. rewrite <-Y,(hit_reserve C T S W j X) in R.
     injection R as ->. split;[now apply (point C T)|auto].
   + right. exists i. split.
     * pose proof (permitted T _ A) as B. unfold allowed in B. rewrite R in B.
       apply (point C T);tauto.
     * intros z Z. assert (Z0:~In z P) by (intro H;apply Z;now apply (point C T)).
       destruct (@pair_names (z::P) (a::map w P) (NoDup_cons _ Z0 Q) (NoDup_cons _ M N)
         ltac:(cbn [length];now rewrite length_map)) as [q F].
       cbn [map] in F. injection F as B G.
       exists q. intros c n. unfold extra. rewrite rel_slots,R.
       assert (Y:holds D n -> q n=w n) by
          (intro H;apply (matched_slots q P w G);now apply (point C T)).
       split.
       -- intros [[H <-]|[-> ->]];[left;split;[auto|symmetry;auto]|right;auto].
       -- intros [[H E]|[E X]].
          ++ left;split;[auto|apply (inject q);now rewrite (Y H)].
          ++ right. split;[apply (inject q)|];congruence.
 - left. apply Base;intros;discriminate.
Qed.
End SlotProjection.


Definition duplication A D E i :=
 exists z X Y, ~holds D z /\
 depicts D (extra D z i) X /\ depicts E (extra D z i) Y /\
 convert (rewrite A) X Y.

Section Suffices.
Variable A:family.
Variables D E:named.
Hypotheses (C:closed D) (B:closed E) (F:face D E) (S:singles D).
Theorem closed_sufficient :
 convert (rewrite A) D E -> (forall i,holds D i -> duplication A D E i) ->
 checked A D E.
Proof.
 intros H Dup. split;auto. split;auto.
 intros t p M _ T N J G w a W Aa.
 set (l:=slots (sample t) w a).
 assert (I:incl l (universe (sample t))) by (apply slots_incl;auto).
 assert (Z:exists c,In c l) by (exists a;unfold l;apply slots_member;auto).
 assert (L:forall c, In c l -> depicts D (claim t [c]) (M (c,false))).
 { intros c X. exact (copy_shape C C T S (I c X) (proj1 (G c (I c X)))). }
 assert (R:forall c, In c l -> depicts E (claim t [c]) (M (c,true))).
 { intros c X. exact (copy_shape C B T S (I c X) (proj2 (G c (I c X)))). }
 intros m M0.
 assert (Free:forall x,m x=false).
 { intro x. destruct (m x) eqn:U;auto. apply (proj1 (M0 x)) in U as [c [u [_ [[_ [P _]] _]]]].
   exfalso. exact (no_positive C P). }
 assert (Aux:forall RR X Y (q:perm),depicts D RR X -> depicts E RR Y ->
    (forall c n,RR c n <-> claim t l (q c) n) -> convert (rewrite A) X Y ->
    exists U V,forms M (CutPlan.side false l) U /\ forms M (CutPlan.side true l) V /\
         travel (acting A) (instance A) m U V).
 { intros RR X Y q V V' Q U.
   exists (num q X),(num q Y). split.
   - exact (depict_forms L Z (depicts_number (claim t l) q V Q)).
   - split;[exact (depict_forms R Z (depicts_number (claim t l) q V' Q))|].
     exact (mask_empty m Free (numbered_conversion q U)). }
 destruct (closed_slots C T S W Aa) as [[q Q]|[i [J0 O]]].
 - assert (E0:depicts E (fun c n=>holds D n /\ n=c) E).
   { pose proof (depicts_self (other_singles F S)) as P. constructor;[exact (values P)| |].
     - intros x X. destruct (outgoing P X) as [Y [n [K T0]]].
       split;auto. exists n. rewrite (root_agreement F n);auto.
     - intros c n K. apply (realizes P c n). now rewrite <- (root_agreement F n). }
   exact (Aux _ _ _ q (depicts_self S) E0 Q H).
 - destruct (Dup i J0) as [z [X [Y [L0 [V [V' U]]]]]].
   destruct (O z L0) as [q Q]. exact (Aux _ _ _ q V V' Q U).
Qed.
End Suffices.

