(* Independent context and output names, Section 7.
   The equimorphism k sends C to K. The maps p and q identify each
   named result with the actual vertices of its wired product. *)
From Coq Require Import List Arith Lia Permutation.
Require Import Sharing Indexed OperationTransport.
Require SumFamily Fresh TermTransport Transport.
Import ListNotations.
Set Implicit Arguments.

Record separate_extension (D E P Q:named) C K G H W V k eta p q : Prop := {
 contexts : graph_ok C /\ graph_ok K /\ SumFamily.compatible [C;K];
 board_left : board_ok D C G W;
 board_right : board_ok E K H V;
 input_pair : aligned D E;
 input_action : forall x,rooted D x -> mates D E x (eta x);
 compatible_boards : compatible_context D E C K W V k eta;
 product_left : equimorphism P (output G W) p;
 product_right : equimorphism Q (output H V) q;
 output_pair : aligned P Q;
 residual_action : forall x y,mates P Q x y ->
    mates D E (p x) (q y) \/ (live C (p x) /\ k (p x)=q y)
}.
Definition separate_plug D E P Q :=
 exists C K G H W V k eta p q, separate_extension D E P Q C K G H W V k eta p q.

Local Lemma eq_identity C : equimorphism C C (fun x=>x).
Proof.
  split;[now rewrite map_id|]. intros x X. rewrite map_id. auto.
Qed.
Local Lemma name_identity D : along D D (fun x=>x).
Proof. split;[apply eq_identity|easy]. Qed.
Local Lemma eq_compose C D E i j (I:equimorphism C D i) (J:equimorphism D E j) :
 equimorphism C E (fun x=>j (i x)).
Proof.
  split.
  - rewrite <- map_map. eapply Permutation_trans;
      [apply Permutation_map; exact (proj1 I)|exact (proj1 J)].
  - intros x X. destruct (proj2 I x X) as [L [R A]].
    rewrite <-map_map,L,R,A. apply (proj2 J). exact (Transport.image I x X).
Qed.

(* A common context is the special case of the identity
   correspondence between two identical copies. *)
Local Lemma compatible_self C : SumFamily.compatible [C;C].
Proof.
  split;intros D E x [<-|[<-|[]]] [<-|[<-|[]]];easy.
Qed.
Local Lemma common_boards D E C G H W V eta :
 board_ok D C G W -> board_ok E C H V ->
 compatible_right D E C W V eta ->
 compatible_context D E C C W V (fun x=>x) eta.
Proof.
  intros L R [A B]. split;[apply eq_identity|]. split.
  - intros x y a X Y Lx Ly. specialize (A _ _ _ X Y Lx Ly).
    destruct (W x) as [u|],(V y) as [v|];try contradiction;auto.
    exact (conj (proj1 (bisim_step A)) A).
  - split;[exact B|]. intros z v Z T.
    exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 R)))) z v Z T)).
Qed.
Lemma separate_of_plug D E P Q X Y :
 plug D E X Y -> renaming P X -> renaming Q Y -> separate_plug D E P Q.
Proof.
  intros (C&G&H&W&V&eta&T) [p A] [q B].
  change (along P X p) in A. change (along Q Y q) in B.
  exists C,C,G,H,W,V,(fun x=>x),eta,p,q. constructor.
  - split;[exact (ctx_ok T)|]. split;[exact (ctx_ok T)|apply compatible_self].
  - exact (first_ok T).
  - exact (second_ok T).
  - exact (paired T).
  - exact (eta_mate T).
  - exact (common_boards (first_ok T) (second_ok T) (compat T)).
  - rewrite <- (out1 T). exact (proj1 A).
  - rewrite <- (out2 T). exact (proj1 B).
  - exact (align_merge (along_align A) (align_merge (residual T) (along_rev B))).
  - intros x y M. exact (inherited T (move_mate A B M)).
Qed.

(* Use one fresh copy of the right context. The map for the left
   context factors through k, so both directions of the switchboard
   comparison survive the change of coordinates. *)
Local Lemma join_boards D E C K J G H G' H' W V W' V' k eta j g h
 (B:graph_ok K) (I:equimorphism K J j)
 (L:moved D C G W D J G' W' (fun x=>x) (fun x=>j (k x)) g)
 (R:moved E K H V E J H' V' (fun x=>x) j h)
 (A:compatible_context D E C K W V k eta) :
 compatible_right D E J W' V' eta.
Proof.
  destruct A as [M [U [T _]]]. split.
  - intros x y a X Y F N. specialize (U _ _ _ X Y F N).
    rewrite (binding L x X),(binding R y Y).
    destruct (W x) as [u|],(V y) as [v|];try contradiction;[|easy].
    exact (send_choice (Some (k u)) (Some v) B I (proj2 U)).
  - intros z Z. destruct (TermTransport.preimage_live (eq_compose M I) z Z) as [x [X <-]].
    rewrite (attachment L x X),(attachment R (k x) (Transport.image M x X)),(T x X).
    now destruct (W x).
Qed.

Local Lemma name_product (P:named) D C G W J U V p i g
 (B:moved D C G W D J U V (fun x=>x) i g)
 (A:equimorphism P (output G W) p) :
 exists X,graph_of X=output U V /\ along P X (fun x=>g (p x)).
Proof.
  destruct (new_valid B) as [_ [N [T _]]].
  exact (transport_names P (output_ok N T) (eq_compose A (new_output B))).
Qed.
Local Lemma fresh_context D E K (B:graph_ok K) :
 exists J j,graph_ok J /\ equimorphism K J j /\
 (forall x,live D x -> ~live J x) /\ (forall x,live E x -> ~live J x).
Proof.
  destruct (Fresh.high (verts D++verts E)) as [n N].
  exists (Fresh.shift n K),(Nat.add n).
  split;[now apply Fresh.shift_ok|]. split;[apply Fresh.shift_map|].
  assert (H:forall x, In x (verts D++verts E) -> ~live (Fresh.shift n K) x).
  { intros x X Y. specialize (N x X). apply in_map_iff in Y as [y [<- _]]. lia. }
  split;intros x X;apply H;apply in_or_app;auto.
Qed.
Lemma plug_of_separate D E P Q : separate_plug D E P Q ->
 exists X Y,plug D E X Y /\ renaming P X /\ renaming Q Y.
Proof.
  intros (C&K&G&H&W&V&k&eta&p&q&S).
  destruct (contexts S) as [A [B _]]. pose proof (proj1 (compatible_boards S)) as I.
  destruct (fresh_context D E B) as (J&j&F&M&U&Z).
  destruct (move_board (name_identity D) (eq_compose I M) A F (board_left S) U)
    as (G'&W'&g&L).
  destruct (move_board (name_identity E) M B F (board_right S) Z)
    as (H'&V'&h&R).
  destruct (name_product P L (product_left S)) as (X&X1&X2).
  destruct (name_product Q R (product_right S)) as (Y&Y1&Y2).
  exists X,Y. split;[|split;[eexists;exact X2|eexists;exact Y2]].
  exists J,G',H',W',V',eta. constructor.
  - exact F.
  - exact (new_valid L).
  - exact (new_valid R).
  - exact (input_pair S).
  - exact (input_action S).
  - exact (join_boards B M L R (compatible_boards S)).
  - exact X1.
  - exact Y1.
  - exact (align_merge (along_rev X2) (align_merge (output_pair S) (along_align Y2))).
  - intros x y T.
    destruct (root_source (proj1 X2) (proj1 T)) as [u [Xu <-]].
    destruct (root_source (proj1 Y2) (proj1 (proj2 T))) as [v [Yv <-]].
    pose proof (mate_cat (name_image X2 Xu)
                  (mate_cat T (mate_rev (name_image Y2 Yv)))) as N.
    destruct (residual_action S N) as [D0|[C0 E0]].
    + left. rewrite (part_input L _ (proj1 (proj1 D0))),
                    (part_input R _ (proj1 (proj1 (proj2 D0)))). exact D0.
    + right. rewrite (part_context L _ C0),<-E0,
                     (part_context R _ (Transport.image I _ C0)).
      split;[exact (Transport.image (eq_compose I M) _ C0)|reflexivity].
Qed.

Theorem common_context D E P Q :
 separate_plug D E P Q <->
 exists X Y,plug D E X Y /\ renaming P X /\ renaming Q Y.
Proof.
  split;[apply plug_of_separate|].
  intros (X&Y&H&A&B). exact (separate_of_plug H A B).
Qed.

(* The two readings generate the same congruence, one-step relation,
   conversions, and joinability, for arbitrary rule and equation sets. *)
Require Import ChurchRosser.
Definition separate_cong := cong renaming indexed separate_plug.
Definition separate_step (rules:Rel named) P Q :=
 indexed P Q \/ exists D E,rules D E /\ separate_plug D E P Q.
Definition separate_joins rules P Q :=
 exists X Y,path (separate_step rules) P X /\ path (separate_step rules) Q Y /\ indexed X Y.
Definition separate_modulo rules :=
 forall X P Q,path (separate_step rules) X P -> path (separate_step rules) X Q ->
 separate_joins rules P Q.

Local Lemma rename_self P : renaming P P.
Proof. exists (fun x=>x). apply name_identity. Qed.
Theorem separate_cong_iff eqns P Q : separate_cong eqns P Q <-> generated eqns P Q.
Proof.
  split.
  - induction 1;[now apply gen|now apply repr|now apply rename|apply refl|
                  now apply sym|eapply trans;eassumption|].
    match goal with B:separate_plug _ _ _ _ |- _ =>
      destruct (plug_of_separate B) as (X&Y&C&A&D) end.
    eapply trans;[apply rename;exact A|].
    eapply trans;[eapply context;eassumption|apply sym,rename;exact D].
  - induction 1;[now apply gen|now apply repr|now apply rename|apply refl|
                  now apply sym|eapply trans;eassumption|].
    eapply context;[eassumption|]. eapply separate_of_plug;[eassumption|apply rename_self|apply rename_self].
Qed.
Theorem separate_step_iff rules P Q :
 separate_step rules P Q <-> named_steps rules P Q.
Proof.
  split.
  - intros [A|(D&E&R&B)];[now left|]. right.
    destruct (plug_of_separate B) as (X&Y&H&S&T). exists D,E,X,Y;auto.
  - intros [A|(D&E&X&Y&R&B&S&T)];[now left|]. right.
    exists D,E. split;[exact R|exact (separate_of_plug B S T)].
Qed.
Theorem separate_path_iff rules P Q :
 path (separate_step rules) P Q <-> path (named_steps rules) P Q.
Proof.
  split;induction 1;[constructor| |constructor|];eapply go;[apply separate_step_iff| |apply separate_step_iff|];eassumption.
Qed.
Theorem separate_convert_iff rules P Q :
 convert (separate_step rules) P Q <-> convert (named_steps rules) P Q.
Proof.
  split;induction 1;try constructor 1.
  - eapply go;[|exact IHpath]. unfold converse_union in *. now rewrite <- !separate_step_iff.
  - eapply go;[|exact IHpath]. unfold converse_union in *. now rewrite !separate_step_iff.
Qed.
Theorem separate_joins_iff rules P Q :
 separate_joins rules P Q <-> named_joins rules P Q.
Proof.
  split;intros (X&Y&H&S&T);exists X,Y;split;[|split| |split];auto;
    apply separate_path_iff;assumption.
Qed.
Theorem separate_modulo_iff rules :
 separate_modulo rules <-> modulo_confluence renaming indexed plug rules.
Proof.
  split;intros H X P Q L R;apply separate_joins_iff;apply (H X P Q);
    apply separate_path_iff;assumption.
Qed.
