(* Rigid quotient of a finite diagram.
   Vertex classes use internal representatives whenever possible.
   A pin class containing an edge is the corresponding output edge.
   The remaining pin classes are numbered separately at each head. *)
Require Import ColBase ColRigidChoice.
From Coq Require Import Arith.Cantor.
Import ListNotations.
Set Implicit Arguments.

Definition tagged_pin_eq (x y:dp) : {x=y}+{x<>y}.
Proof. unfold dp in *;decide equality;[apply pin_eq|apply Nat.eq_dec]. Defined.
Definition default_pin : dp := (0,Iroot 0 0).
Definition edge_tag (p:dp) :=
 match snd p with Iedge _ _=>true | Iroot _ _=>false end.
Definition root_tag (p:dp) := negb (edge_tag p).

Section Construction.
Variables (J:list nat) (A:nat->graph).
Variables (b:dv->dv->bool) (e:dp->dp->bool).

Definition vtags : list dv := flat_map (fun i=>map (pair i) (verts (A i))) J.
Definition ptags : list dp := flat_map (fun i=>map (pair i) (pins (A i))) J.
Definition internal_tag (u:dv) :=
 match label (A (fst u)) (snd u) with inl _=>true | inr _=>false end.
Definition vcanon := choose vtags b internal_tag.
Definition pcanon := choose ptags e edge_tag.
Definition vcode u := Cantor.to_nat (vcanon u).
Definition owner p := vcode (taghead A p).
Definition row := bucket tagged_pin_eq ptags pcanon root_tag owner.
Definition slot := number tagged_pin_eq ptags pcanon root_tag owner.
Definition code_pin (p:dp) :=
 match snd p with
 | Iedge u k=>Iedge (vcode (fst p,u)) k
 | Iroot _ _=>Iroot (owner p) (slot p)
 end.
Definition pcode p := code_pin (pcanon p).
Definition rigid_arms : family := fun i=>
 (fun x=>vcode (i,x),fun p=>pcode (i,p)).
Definition op_label (n:nat) :=
 let u:=Cantor.of_nat n in
 match label (A (fst u)) (snd u) with
 | inl a=>inl a
 | inr _=>inr n
 end.
Definition op_args (n:nat) :=
 let u:=Cantor.of_nat n in
 map (fun x=>vcode (fst u,x)) (args (A (fst u)) (snd u)).
Definition rigid_graph :=
 Graph (nodup Nat.eq_dec (map vcode vtags)) op_label op_args
       (fun x=>length (row x)).
Local Notation Q:=rigid_graph.

Lemma vertices_spec u : In u vtags <-> vin J A u.
Proof.
 destruct u as [i x]. unfold vtags;rewrite in_flat_map.
 split.
 - intros (j&U&V). apply in_map_iff in V as (z&E&X). inversion E;subst;split;auto.
 - intros [I X]. exists i;split;[exact I|apply in_map;exact X].
Qed.
Lemma pins_tag_spec p : In p ptags <-> pinin J A p.
Proof.
 destruct p as [i j]. unfold ptags;rewrite in_flat_map.
 split.
 - intros (k&U&V). apply in_map_iff in V as (z&E&X).
   inversion E;subst. split;[exact U|apply pins_spec;exact X].
 - intros [I X]. exists i;split;[exact I|apply in_map,pins_spec;exact X].
Qed.
Lemma class_vertex u (U:vin J A u) : live Q (vcode u).
Proof.
 change (In (vcode u) (nodup Nat.eq_dec (map vcode vtags))).
 apply nodup_In,in_map,vertices_spec;exact U.
Qed.
Lemma vertex_hit x (X:live Q x) : exists u,vin J A u /\ vcode u=x.
Proof.
 change (In x (nodup Nat.eq_dec (map vcode vtags))) in X.
 apply nodup_In in X. apply in_map_iff in X as (u&Y&U).
 exists u;split;[apply vertices_spec;exact U|exact Y].
Qed.

Variable ar:nat->nat.
Variable ds:arrows.
Hypothesis O:okobjs ar J A.
Hypothesis R:rigid_closed J A ds b e.
Lemma obj_ok i (I:In i J) : graph_ok (A i).
Proof. exact (proj1 (O i I)). Qed.
Lemma vertex_equivalence : eqtable (fun x=>In x vtags) b.
Proof.
 constructor.
 - intros x X;apply (eq_self (veq R)),vertices_spec;auto.
 - intros x y X Y E;apply (eq_rev (veq R));try now apply vertices_spec.
   exact E.
 - intros x y z X Y Z E F;apply (eq_cat (veq R) x y z);try now apply vertices_spec. all:assumption.
Qed.
Lemma pin_equivalence : eqtable (fun x=>In x ptags) e.
Proof.
 constructor.
 - intros x X;apply (eq_self (peq R)),pins_tag_spec;auto.
 - intros x y X Y E;apply (eq_rev (peq R));try now apply pins_tag_spec.
   exact E.
 - intros x y z X Y Z E F;apply (eq_cat (peq R) x y z);try now apply pins_tag_spec. all:assumption.
Qed.
Lemma vc_good u (U:vin J A u) : vin J A (vcanon u) /\ b u (vcanon u)=true.
Proof.
 apply vertices_spec in U. rewrite <- vertices_spec.
 exact (choose_spec _ _ internal_tag (eq_self vertex_equivalence) _ U).
Qed.
Lemma pc_good p (P:pinin J A p) : pinin J A (pcanon p) /\ e p (pcanon p)=true.
Proof.
 apply pins_tag_spec in P. rewrite <- pins_tag_spec.
 exact (choose_spec _ _ edge_tag (eq_self pin_equivalence) _ P).
Qed.
Lemma vc_prefer u (U:vin J A u) (W:internal_tag u=true) : internal_tag (vcanon u)=true.
Proof.
 apply vertices_spec in U.
 exact (choose_wanted _ _ _ (eq_self vertex_equivalence) _ U W).
Qed.
Lemma pc_prefer p (P:pinin J A p) (W:edge_tag p=true) : edge_tag (pcanon p)=true.
Proof.
 apply pins_tag_spec in P.
 exact (choose_wanted _ _ _ (eq_self pin_equivalence) _ P W).
Qed.
Lemma vc_eq u v (U:vin J A u) (V:vin J A v) :
 vcode u=vcode v <-> b u v=true.
Proof.
 apply vertices_spec in U,V. unfold vcode.
 rewrite <- (choose_iff _ _ internal_tag (eq_self vertex_equivalence)
          (eq_rev vertex_equivalence) (eq_cat vertex_equivalence) _ _ U V).
 split;[|intros E;now f_equal].
 intro E. apply (f_equal Cantor.of_nat) in E. now rewrite !Cantor.cancel_of_to in E.
Qed.
Lemma pc_eq p q (P:pinin J A p) (T:pinin J A q) :
 pcanon p=pcanon q <-> e p q=true.
Proof.
 apply pins_tag_spec in P,T.
 exact (choose_iff _ _ edge_tag (eq_self pin_equivalence)
          (eq_rev pin_equivalence) (eq_cat pin_equivalence) _ _ P T).
Qed.

Lemma head_tagged p (P:pinin J A p) : vin J A (taghead A p).
Proof.
 destruct p as [i j], P as [I U]. split;[exact I|exact (head_in (obj_ok _ I) _ U)].
Qed.
Lemma head_equal p q (P:pinin J A p) (T:pinin J A q) (B:e p q=true) :
 owner p=owner q.
Proof.
 apply (proj2 (vc_eq (head_tagged P) (head_tagged T))). exact (glue_heads R P T B).
Qed.
Lemma vc_fixed u (U:vin J A u) : vcode (vcanon u)=vcode u.
Proof.
 destruct (vc_good U) as [A0 B]. symmetry. apply (proj2 (vc_eq U A0));exact B.
Qed.

Lemma compatible_inputs i x j y (I:In i J) (K:In j J)
 (X:internal (A i) x) (Y:internal (A j) y) (B:b (i,x) (j,y)=true) :
 label (A i) x=label (A j) y /\
 map (fun z=>vcode (i,z)) (args (A i) x)=map (fun z=>vcode (j,z)) (args (A j) y).
Proof.
 destruct (glue_ops R i j I K X Y B) as [E F].
 split;auto. destruct X as [X [a M]],Y as [Y _].
 assert (N:length (args (A i) x)=length (args (A j) y)).
 { rewrite (proj1 (proj2 (O i I)) _ _ X M).
   symmetry;apply (proj1 (proj2 (O j K)) _ _ Y). now rewrite <- E. }
 apply nth_ext with (d:=vcode (i,0))(d':=vcode (j,0)).
 - now rewrite !length_map.
 - intros n H. rewrite length_map in H.
   rewrite (map_nth (fun z=>vcode (i,z)) _ 0 n),
           (map_nth (fun z=>vcode (j,z)) _ 0 n).
   assert (P:pinin J A (i,Iedge x n)) by (split;[exact I|split;assumption]).
   assert (T:pinin J A (j,Iedge y n)).
   { split;[exact K|split;[exact Y|exact (eq_ind _ (fun l=>n<l) H _ N)]]. }
   exact (head_equal P T (F n H)).
Qed.

Lemma op_preserved i x (I:In i J) (X:internal (A i) x) :
 label Q (vcode (i,x))=label (A i) x /\
 args Q (vcode (i,x))=map (fun z=>vcode (i,z)) (args (A i) x).
Proof.
 assert (U:vin J A (i,x)) by (split;[exact I|exact (proj1 X)]).
 destruct (vc_good U) as [V E].
 assert (W:internal_tag (i,x)=true).
 { destruct (proj2 X) as (a&M). unfold internal_tag;cbn [fst snd]. rewrite M;reflexivity. }
 pose proof (vc_prefer U W) as F.
 change (op_label (vcode (i,x))=label (A i) x /\
    op_args (vcode (i,x))=map (fun z=>vcode (i,z)) (args (A i) x)).
 assert (D0:Cantor.of_nat (vcode (i,x))=vcanon (i,x)) by apply Cantor.cancel_of_to.
 unfold op_label,op_args. rewrite D0.
 destruct (vcanon (i,x)) as [j y]. destruct V as [K Y].
 unfold internal_tag in F;cbn [fst snd] in *.
 destruct (label (A j) y) as [a|a] eqn:T;[|discriminate].
 assert (L:internal (A j) y) by (split;[exact Y|exists a;exact T]).
 destruct (compatible_inputs I K X L E) as [G D].
 split;congruence.
Qed.


Lemma canon_origin x (X:live Q x) :
 vin J A (Cantor.of_nat x) /\ vcode (Cantor.of_nat x)=x.
Proof.
 destruct (vertex_hit _ X) as (u&U&F);subst x.
 assert (T:Cantor.of_nat (vcode u)=vcanon u) by apply Cantor.cancel_of_to.
 rewrite T. split;[exact (proj1 (vc_good U))|exact (vc_fixed U)].
Qed.
Lemma op_origin x (X:internal Q x) :
 exists i y,In i J /\ internal (A i) y /\ vcode (i,y)=x.
Proof.
 destruct X as [X [a L]]. destruct (canon_origin _ X) as [V E].
 change (op_label x=inl a) in L. unfold op_label in L.
 destruct (Cantor.of_nat x) as [i y]. destruct V as [I Y].
 cbn [fst snd] in *. destruct (label (A i) y) as [k|k] eqn:H;[|discriminate].
 exists i,y;split;auto. split;auto. split;[exact Y|exists k;exact H].
Qed.
Lemma free_label x a (E:label Q x=inr a) : x=a.
Proof.
 change (op_label x=inr a) in E. unfold op_label in E.
 destruct (label _ _);congruence.
Qed.
Lemma graph_good : graph_ok Q.
Proof.
 constructor.
 - apply NoDup_nodup.
 - intros x z X Z. destruct (canon_origin _ X) as [V _].
   change (In z (op_args x)) in Z. unfold op_args in Z.
   destruct (Cantor.of_nat x) as [i y]. destruct V as [I Y].
   apply in_map_iff in Z as (w&<-&W). apply class_vertex.
   split;[exact I|exact (closed_args (obj_ok _ I) _ _ Y W)].
 - intros x a X L. destruct (canon_origin _ X) as [V _].
   change (op_label x=inr a) in L. change (op_args x=[]).
   unfold op_label in L;unfold op_args. destruct (Cantor.of_nat x) as [i y].
   destruct V as [I Y]. cbn [fst snd] in *.
   destruct (label (A i) y) as [k|k] eqn:H;[discriminate|].
   rewrite (leaf (obj_ok _ I) _ Y H);reflexivity.
Qed.
Lemma graph_rank : ranked ar Q.
Proof.
 intros x a X E. assert (H:internal Q x) by (split;[exact X|exists a;exact E]).
 destruct (op_origin H) as (i&y&I&Y&<-).
 destruct (op_preserved I Y) as [M K].
 rewrite K,length_map. apply (proj1 (proj2 (O i I)));[exact (proj1 Y)|].
 now rewrite <-M.
Qed.

Lemma pcode_edge i x k (P:pinin J A (i,Iedge x k)) :
 pcode (i,Iedge x k)=Iedge (vcode (i,x)) k.
Proof.
 destruct (pc_good P) as [T E]. pose proof (pc_prefer P eq_refl) as W.
 unfold pcode. destruct (pcanon (i,Iedge x k)) as [j [y l|y l]];[|discriminate].
 destruct (glue_edges R P T E) as [N B]. subst l.
 assert (U:vin J A (i,x)) by (split;[exact (proj1 P)|exact (proj1 (proj2 P))]).
 assert (V:vin J A (j,y)) by (split;[exact (proj1 T)|exact (proj1 (proj2 T))]).
 change (Iedge (vcode (j,y)) k=Iedge (vcode (i,x)) k).
 now rewrite (proj2 (vc_eq U V) B).
Qed.

Lemma edge_valid i x k (P:pinin J A (i,Iedge x k)) :
 valid Q (Iedge (vcode (i,x)) k) /\
 head Q (Iedge (vcode (i,x)) k)=owner (i,Iedge x k).
Proof.
 destruct P as [I V]. change (In i J) in I.
 pose proof (edge_int (obj_ok i I) V) as X.
 destruct (op_preserved I X) as [_ M]. destruct V as [Y N].
 change (k<length (args (A i) x)) in N.
 split.
 - split;[apply class_vertex;split;auto|now rewrite M,length_map].
 - change (nth k (args Q (vcode (i,x))) 0=vcode (i,nth k (args (A i) x) 0)).
   rewrite M. transitivity (nth k (map (fun z=>vcode (i,z)) (args (A i) x)) (vcode (i,0))).
   + apply nth_indep;now rewrite length_map.
   + exact (map_nth (fun z=>vcode (i,z)) (args (A i) x) 0 k).
Qed.


Lemma numbered_root p (P:pinin J A p) (B:root_tag (pcanon p)=true) :
 slot (pcanon p)<length (row (owner (pcanon p))) /\
 nth (slot (pcanon p)) (row (owner (pcanon p))) default_pin=pcanon p.
Proof.
 exact (number_export tagged_pin_eq ptags pcanon root_tag owner p default_pin
     (proj2 (pins_tag_spec _) P) B).
Qed.
Lemma pin_valid p (P:pinin J A p) :
 valid Q (pcode p) /\ head Q (pcode p)=owner p.
Proof.
 destruct (pc_good P) as [T E]. rewrite (head_equal P T E).
 unfold pcode. destruct (pcanon p) as [i [x k|x k]] eqn:H.
 - exact (edge_valid T).
 - assert (W:root_tag (pcanon p)=true) by (rewrite H;reflexivity).
   pose proof (proj1 (numbered_root P W)) as N;rewrite H in N.
   split;[|reflexivity]. split;[apply class_vertex;exact (head_tagged T)|exact N].
Qed.
Lemma roots_hit x k (K:valid Q (Iroot x k)) :
 exists p,pinin J A p /\ pcode p=Iroot x k.
Proof.
 pose proof (number_import tagged_pin_eq ptags pcanon root_tag owner x default_pin (proj2 K))
   as U.
 set (r:=nth k (row x) default_pin).
 change ((exists y,In y ptags /\ pcanon y=r) /\ root_tag r=true /\ owner r=x /\
          slot r=k) in U.
 destruct U as [(p&P&E) [W [H M]]].
 exists p. split;[now apply pins_tag_spec|].
 unfold pcode;rewrite E. destruct r as [i [v j|v j]];[discriminate|].
 change (Iroot (owner (i,Iroot v j)) (slot (i,Iroot v j))=Iroot x k).
 now rewrite H,M.
Qed.

Lemma pcode_eq p q (P:pinin J A p) (T:pinin J A q) :
 pcode p=pcode q <-> e p q=true.
Proof.
 rewrite <- (pc_eq P T). unfold pcode. split;[|now intros ->].
 pose proof (proj1 (pc_good P)) as U. pose proof (proj1 (pc_good T)) as V.
 pose proof (numbered_root P) as M. pose proof (numbered_root T) as N.
 destruct (pcanon p) as [i [x k|x k]] eqn:A0,
          (pcanon q) as [j [y l|y l]] eqn:B0;try discriminate.
 - change (Iedge (vcode (i,x)) k=Iedge (vcode (j,y)) l -> (i,Iedge x k)=(j,Iedge y l)).
   intro H. injection H as Y Z. subst l.
   assert (X:vin J A (i,x)) by (split;[exact (proj1 U)|exact (proj1 (proj2 U))]).
   assert (W:vin J A (j,y)) by (split;[exact (proj1 V)|exact (proj1 (proj2 V))]).
   pose proof (proj1 (vc_eq X W) Y) as F.
   pose proof (edge_int (obj_ok i (proj1 U)) (proj2 U)) as B.
   pose proof (edge_int (obj_ok j (proj1 V)) (proj2 V)) as C.
   pose proof (proj2 (glue_ops R i j (proj1 U) (proj1 V) B C F)
                  k (proj2 (proj2 U))) as J0.
   rewrite <-A0,<-B0. apply (proj2 (pc_eq P T)).
   pose proof (proj2 (pc_good P)) as R1. pose proof (proj2 (pc_good T)) as R2.
   rewrite A0 in R1;rewrite B0 in R2.
   exact (eq_cat (peq R) _ _ _ P V T (eq_cat (peq R) _ _ _ P U V R1 J0)
            (eq_rev (peq R) _ _ T V R2)).
 - change (Iroot (owner (i,Iroot x k)) (slot (i,Iroot x k)) =
           Iroot (owner (j,Iroot y l)) (slot (j,Iroot y l)) -> (i,Iroot x k)=(j,Iroot y l)).
   intro H. injection H as Y Z.
   pose proof (proj2 (M eq_refl)) as F. pose proof (proj2 (N eq_refl)) as G.
   rewrite Y,Z in F;congruence.
Qed.


Lemma quotient_arm i (I:In i J) : rigid (A i) Q (rigid_arms i).
Proof.
 constructor.
 - intros x X. apply class_vertex;split;assumption.
 - intros x X;exact (op_preserved I X).
 - intros u k K;apply pcode_edge;split;assumption.
 - intros j V. exact (proj1 (pin_valid (p:=(i,j)) (conj I V))).
 - intros j V. exact (proj2 (pin_valid (p:=(i,j)) (conj I V))).
Qed.
Lemma graph_regular : regular Q.
Proof.
 intros x X. destruct (vertex_hit _ X) as ([i y]&[I Y]&<-).
 change (In i J) in I;change (live (A i) y) in Y.
 destruct (proj2 (proj2 (O i I)) y Y) as [B|(j&U&H)].
 - left;split;[exact X|]. destruct (proj2 B) as (a&E).
   exists a;now rewrite (proj1 (op_preserved I B)).
 - right. exists (ci (rigid_arms i) j). split.
   + exact (rp (quotient_arm i I) _ U).
   + rewrite (rh (quotient_arm i I) _ U),H;reflexivity.
Qed.

Theorem rigid_quotient : quotient ar J A b e Q rigid_arms.
Proof.
 constructor.
 - split;[exact graph_good|split;[exact graph_rank|exact graph_regular]].
 - exact quotient_arm.
 - intros [i x] [j y] X Y;exact (vc_eq X Y).
 - intros [i p] [j q] P T;exact (pcode_eq P T).
 - intros x X. destruct (vertex_hit _ X) as ([i y]&U&E);exists (i,y);auto.
 - intros x k K. destruct (roots_hit K) as ([i p]&U&E);exists (i,p);auto.
 - intros x X;exact (op_origin X).
 - intros x y a _ _ P T. exact (eq_trans (free_label _ P) (eq_sym (free_label _ T))).
Qed.

End Construction.

(* The data of the quotient depend only on the listed objects and
   the tables. Arrow well-formedness is used upstream in closing
   the tables. No proof is inspected by the quotient computation. *)
Definition build_quotient ar J A ds b e
 (O:okobjs ar J A) (W:okds J A ds) (R:rigid_closed J A ds b e) :
 {Q:graph & {g:family | quotient ar J A b e Q g}} :=
 existT _ (rigid_graph J A b e)
   (exist _ (rigid_arms J A b e) (rigid_quotient O R)).

