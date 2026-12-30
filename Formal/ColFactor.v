(* The first quotient presents exactly the ordinary maps obeying the
   remaining, local, sprout equations. No choice principles are used. *)
Require Import ColBase.
Import ListNotations.
Set Implicit Arguments.

Definition tagged {X:Type} (J:list nat) (U:nat->list X) :=
 flat_map (fun i=>map (fun x=>(i,x)) (U i)) J.
Lemma in_tag X (J:list nat) (U:nat->list X) i x :
 In (i,x) (tagged J U) <-> In i J /\ In x (U i).
Proof.
 unfold tagged. rewrite in_flat_map. split.
 - intros [j [Y Z]]. apply in_map_iff in Z as [v [B C]]. inversion B;subst;auto.
 - intros [I X0]. exists i;split;auto. exact (in_map (fun z=>(i,z)) _ _ X0).
Qed.
Definition tagsV J A := tagged J (fun i=>verts (A i)).
Definition tagsP J A := tagged J (fun i=>pins (A i)).
Lemma vspec J A p : In p (tagsV J A)<->vin J A p.
Proof. destruct p;apply in_tag. Qed.
Lemma pspec J A p : In p (tagsP J A)<->pinin J A p.
Proof. destruct p as [i p]. unfold tagsP. rewrite in_tag,pins_spec. reflexivity. Qed.

Definition sprtest (G:graph) (p:nat*nat) :=
 match label G (fst p),label G (snd p) with
 | inr a,inr b=>Nat.eqb a b | _,_=>false end.
Definition sprpairs G := filter (sprtest G) (list_prod (verts G) (verts G)).
Definition requirements J A (g:family) :=
 flat_map (fun i=>map (fun z=>(cv (g i) (fst z),cv (g i) (snd z))) (sprpairs (A i))) J.
Lemma spr_spec G x y : In (x,y) (sprpairs G) <->
 live G x /\ live G y /\ exists a,label G x=inr a /\ label G y=inr a.
Proof.
 unfold sprpairs. rewrite filter_In,in_prod_iff. unfold sprtest,live;cbn.
 destruct (label G x) as [a|a],(label G y) as [b|b];try rewrite Nat.eqb_eq;
 (split;[intros [[X Y] H];try discriminate;subst;eauto|intros [X [Y [c [E F]]]];inversion E;inversion F;subst;auto]).
Qed.
Lemma req_spec J A g x y :
 In (x,y) (requirements J A g) <-> exists i u v a,In i J /\
 live (A i) u /\ live (A i) v /\ label (A i) u=inr a /\
 label (A i) v=inr a /\ cv (g i) u=x /\ cv (g i) v=y.
Proof.
 unfold requirements;rewrite in_flat_map. split.
 - intros [i [I H]]. apply in_map_iff in H as [[u v] [F B]].
   apply spr_spec in B as [U [V [a [K L]]]]. cbn in F;inversion F;subst. exists i,u,v,a;repeat split;auto.
 - intros (i&u&v&a&I&U&V&K&L&<-&<-). exists i;split;auto.
   apply in_map_iff;exists (u,v);split;[reflexivity|]. apply spr_spec;eauto.
Qed.
Definition pull {X Y:Type} (xs:list X) (dec:forall a b:Y,{a=b}+{a<>b})
 (m:X->Y) (d:X) (y:Y) :=
 match find (fun x=>if dec (m x) y then true else false) xs with
 | Some x=>x | None=>d end.
Lemma pull_at X Y xs dec (m:X->Y) d (x:X) (I:In x xs) :
 In (pull xs dec m d (m x)) xs /\ m (pull xs dec m d (m x))=m x.
Proof.
 unfold pull. destruct (find _ _) as [a|] eqn:E.
 - apply find_some in E as [M K]. destruct (dec _ _);auto;discriminate.
 - pose proof (find_none _ _ E x I) as F. cbn beta in F. destruct (dec (m x) (m x));congruence.
Qed.

Section Factor.
Context {ar J A ds b e Q g} (O:okobjs ar J A) (C:rigid_closed J A ds b e)
 (F:forced ar J A ds b e) (M:quotient ar J A b e Q g).
Let okQ:=proj1 (qo M).
Let E:=requirements J A g.
Lemma req_live : equations Q E.
Proof.
 intros x y H. apply req_spec in H as (i&u&v&a&I&U&V&L&K&<-&<-).
 split;apply (rv (qa M _ I));auto.
Qed.
Lemma allpins j (H:valid Q j) : exists p,pinin J A p /\ pm g p=j.
Proof.
 destruct j as [x k|x k];[|exact (qroot M H)].
 destruct (qop M (edge_int okQ H)) as (i&y&I&Y&L);subst x.
 pose proof (qa M i I) as T. destruct H as [_ B].
 rewrite (proj2 (ri T Y)),length_map in B.
 exists (i,Iedge y k). split;[split;auto;exact (conj (proj1 Y) B)|].
 exact (re T (conj (proj1 Y) B)).
Qed.
Definition coneof (m:cmap) : family := fun i=>comp m (g i).
Lemma givecone P m (Z:object ar P) (B:arrow Q P m) (R:respects E P m) :
 cone ar J A (given ds) P (coneof m).
Proof.
 split;auto. split.
 - intros i I. pose proof (qa M i I) as U. constructor.
   + intros x X;exact (v_live B _ (rv U _ X)).
   + intros x X. destruct (ri U X) as [L K].
     assert (G:internal Q (cv (g i) x)).
     { split;[apply (rv U);exact (proj1 X)|]. rewrite L;exact (proj2 X). }
     destruct (v_internal B G) as [W T].
     split;[exact (eq_trans W L)|]. rewrite K,map_map in T;exact T.
   + intros u k V. change (ci m (ci (g i) (Iedge u k))=Iedge (cv m (cv (g i) u)) k).
     pose proof (rp U _ V) as W. rewrite (re U V) in W|-*. exact (i_edge B W).
   + intros j V;exact (i_valid B _ (rp U _ V)).
   + intros j V. exact (eq_trans (i_commute B _ (rp U _ V)) (f_equal _ (rh U _ V))).
   + intros x y a X Y T K. apply (R (cv (g i) x) (cv (g i) y)).
     apply req_spec. exists i,x,y,a;repeat split;auto.
 - intros i j a I K D S. split.
   + intros x X. apply (f_equal (cv m)).
     symmetry. apply (proj2 (@qv _ _ _ _ _ _ _ M (i,x) (j,cv a x)
      (conj I X) (conj K (v_live S _ X)))). exact (along_v C _ _ _ D _ X).
   + intros x X. apply (f_equal (ci m)).
     symmetry. apply (proj2 (@qp _ _ _ _ _ _ _ M (i,x) (j,ci a x)
      (conj I X) (conj K (i_valid S _ X)))). exact (along_p C _ _ _ D _ X).
Qed.

Section Given.
Context {H:graph} {f:family} (Z:cone ar J A (given ds) H f).
Definition fact : cmap :=
 (fun x=>vm f (pull (tagsV J A) Nat.eq_dec (vm g) (0,0) x),
  fun p=>pm f (pull (tagsP J A) pin_eq (pm g) (0,missing) p)).
Lemma through_v u (U:vin J A u) : cv fact (vm g u)=vm f u.
Proof.
 destruct (@pull_at _ _ _ Nat.eq_dec (vm g) (0,0) u (proj2 (vspec J A u) U))
  as [V K]. apply vspec in V.
 exact (proj1 (F Z) _ _ V U (proj1 (qv M V U) K)).
Qed.
Lemma through_p u (U:pinin J A u) : ci fact (pm g u)=pm f u.
Proof.
 destruct (@pull_at _ _ _ pin_eq (pm g) (0,missing) u (proj2 (pspec J A u) U))
  as [V K]. apply pspec in V.
 exact (proj2 (F Z) _ _ V U (proj1 (qp M V U) K)).
Qed.
Lemma through_x i x (I:In i J) (X:live (A i) x) : cv fact (cv (g i) x)=cv (f i) x.
Proof. exact (@through_v (i,x) (conj I X)). Qed.
Lemma through_j i p (I:In i J) (X:valid (A i) p) : ci fact (ci (g i) p)=ci (f i) p.
Proof. exact (@through_p (i,p) (conj I X)). Qed.
Let maps:=proj1 (proj2 Z).
Lemma fact_live x (X:live Q x) : live H (cv fact x).
Proof.
 destruct (qcover M x X) as [[i u] [[I U] K]].
 subst x. rewrite through_v by (split;auto). exact (v_live (maps _ I) _ U).
Qed.
Theorem fact_arrow : arrow Q H fact.
Proof.
 constructor;[apply fact_live| | | | |].
 - intros x X. destruct (qop M X) as (i&u&I&U&<-).
   rewrite (@through_x i u I (proj1 U)).
   destruct (v_internal (maps i I) U) as [K N]. destruct (ri (qa M i I) U) as [T D].
   rewrite D,K,N,T,map_map. split;auto. apply map_ext_in.
   intros z Z0;symmetry;apply through_x;auto. exact (closed_args (proj1 (O i I)) _ _ (proj1 U) Z0).
 - intros x k K. pose proof (edge_int okQ K) as X.
   destruct (qop M X) as (i&u&I&U&<-).
   assert (L:valid (A i) (Iedge u k)).
   { destruct K as [_ K]. rewrite (proj2 (ri (qa M i I) U)),length_map in K.
     exact (conj (proj1 U) K). }
   rewrite <-(re (qa M i I) L),through_j by auto.
   rewrite (@through_x i u I (proj1 U)). exact (i_edge (maps i I) L).
 - intros p P. destruct (allpins p P) as [[i q] [[I T] <-]].
   rewrite through_p by (split;auto). exact (i_valid (maps _ I) _ T).
 - intros p P. destruct (allpins p P) as [[i q] [[I T] <-]].
   change (head H (ci fact (ci (g i) q))=cv fact (head Q (ci (g i) q))).
   rewrite (rh (qa M i I) q T), (@through_j i q I T).
   rewrite (@through_x i _ I (head_in (proj1 (O i I)) q T)). exact (i_commute (maps i I) q T).
 - intros x y a X Y L K. assert (x=y) by (eapply qfree;eauto). subst.
   apply bisim_refl;[exact (proj1 (proj1 Z))|apply fact_live;auto].
Qed.
Theorem fact_respects : respects E H fact.
Proof.
 intros a z L. apply req_spec in L as (i&x&y&t&I&X&Y&B&D&<-&<-).
 rewrite (@through_x i _ I X),(@through_x i _ I Y). eapply v_sprout; eauto.
Qed.
Lemma fact_same i (I:In i J) : same (A i) (comp fact (g i)) (f i).
Proof. split;[exact (fun x X=>@through_x i x I X)|exact (fun p P=>@through_j i p I P)]. Qed.
End Given.
End Factor.
