(* Residual support is transferred by the original correspondence on
   rooted inputs and the identity on context vertices. *)
From Coq Require Import List Arith Bool Lia.
Require Import Wiring Sharing Sums Indexed Interface Product ContextStage FiniteStages
 Monotonicity RootMaps Protocol Balance BalancedCharges BalancedBoard.
Set Implicit Arguments.

Lemma before_root (D:named) K G W (A:beside D K G) x (X:rooted (output G W) x) :
 rooted D x \/ live K x.
Proof.
 destruct X as [X Y]. apply output_live in X. destruct (part_cases A _ (proj1 X)) as [B|B];auto.
 left;split;auto. rewrite (proj2 (proj2 (proj2 (whole_left A _ B)))).
 change (0<roots G x-load G W x) in Y;lia.
Qed.
Lemma previous_root (D E:named) K G H W V (A:beside D K G) (B:beside E K H)
 (P:follows (pin D E K) W V) (x y:nat) (M:pin D E K x y)
 (U:load G W x=load H V y /\ roots G x=roots H y) :
 (rooted (output G W) x <-> rooted (output H V) y) /\
 roots (output G W) x=roots (output H V) y.
Proof.
 assert (L:live G x /\ live H y).
 { destruct M as [[X [Y _]]|[X <-]].
   - split;[apply (whole_left A _ (proj1 X))|apply (whole_left B _ (proj1 Y))].
   - split;[apply (whole_right A _ X)|apply (whole_right B _ X)]. }
 assert (Z:roots (output G W) x=roots (output H V) y).
 { change (roots G x-load G W x=roots H y-load H V y);destruct U;congruence. }
 split;auto. unfold rooted. rewrite Z,!wire_live.
 specialize (P _ _ M). destruct (W x),(V y);intuition discriminate.
Qed.

Section NameProduct.
Context {D E X:named} {K G H:graph} {W V:board}.
Variable O:graph_of X=output G W.
Variable A:board_ok D K G W.
Variable B:board_ok E K H V.
Variable R:aligned D E.
Variable P:follows (pin D E K) W V.
Variable M:forall x y,pin D E K x y -> load G W x=load H V y /\ roots G x=roots H y.
Let back:=fun y=>if in_dec Nat.eq_dec y (verts K) then y else RootMaps.transport E D y.
Lemma previous x y (J:pin D E K x y) :
 (rooted X x <-> rooted (output H V) y) /\ roots X x=roots (output H V) y.
Proof.
 rewrite O;exact (@previous_root D E K G H W V (proj1 A) (proj1 B) P x y J (M J)).
Qed.
Lemma returns y (Y:rooted (output H V) y) : pin D E K (back y) y.
Proof.
 unfold back;destruct in_dec as [Y0|Y0];[right;auto|].
 destruct (@before_root E K H V (proj1 B) y Y) as [J|J];[|contradiction].
 left. destruct (proj2 R _ J) as [x [X1 [_ [K0 T]]]].
 unfold RootMaps.transport. rewrite <- K0,(lookup _ X1). unfold mates;auto.
Qed.
Lemma output_names :
 exists Y:named,graph_of Y=output H V /\ aligned X Y /\
   forall x y,mates X Y x y -> pin D E K x y.
Proof.
 set (n:=fun y=>name X (back y)).
 assert (U:unique_on (pin D E K)) by
    (apply pin_function;exact (separate (proj1 A) (proj1 (proj2 A)))).
 assert (D0:forall y z, rooted (output H V) y -> rooted (output H V) z -> n y=n z -> y=z).
 { intros y z Y Z T. pose proof (returns Y) as Y0. pose proof (returns Z) as Z0.
   pose proof (distinct X (proj2 (proj1 (previous Y0)) Y) (proj2 (proj1 (previous Z0)) Z) T) as K0.
   rewrite K0 in Y0. exact (U _ _ _ Y0 Z0). }
 pose proof (output_ok (proj1 (proj2 B)) (proj1 (proj2 (proj2 B)))) as H0.
 set (Y:=@Named (output H V) n H0 D0).
 assert (Q:forall y,rooted Y y -> mates X Y (back y) y).
 { intros y Y0. destruct (previous (returns Y0)) as [K0 T].
   split;[apply K0;auto|split;[exact Y0|split;[reflexivity|exact T]]]. }
 assert (F:forall x y,mates X Y x y -> pin D E K x y).
 { intros x y T. rewrite (mate_unique (mate_rev T) (mate_rev (Q _ (proj1 (proj2 T))))).
   exact (returns (proj1 (proj2 T))). }
 exists Y;split;[reflexivity|split;auto]. split;[|eauto].
 intros x X0.
 assert (E0:exists y,pin D E K x y).
 { pose proof X0 as X1. rewrite O in X1.
   destruct (@before_root D K G W (proj1 A) x X1) as [J|J].
   - destruct (proj1 R _ J) as [y K0];exists y;left;auto.
   - exists x;right;auto. }
 destruct E0 as [y K0]. pose proof (proj1 (proj1 (previous K0)) X0) as Y0.
 assert (T:x=back y) by
   (exact (@pin_function E D K (separate (proj1 B) (proj1 (proj2 B))) y x (back y)
       (pin_rev K0) (pin_rev (returns Y0)))).
 exists y;rewrite T;apply Q;exact Y0.
Qed.
End NameProduct.

Theorem balanced_outer D E X K G W
 (R:face D E) (T:forall a,toll D a=toll E a) (C:graph_ok K)
 (P:board_ok D K G W) (U:same_targets D W)
 (O:graph_of X=output G W) (N:clean_board D K W)
 (F:forall x,live E x -> ~live K x) :
 exists Y H V,extension D E X Y K G H W V (RootMaps.transport D E) /\
      uniform_pair D E W V /\ clean_board E K V.
Proof.
 destruct (find_recipe P U) as [b [B [I J]]].
 destruct (combined_sum (well E) C F) as [H A].
 pose proof (board_reset R T C P A H B I J N) as Q.
 pose proof (follows_reset R P A H B) as Z.
 pose proof (charge_reset R T C P A H B I) as L.
 destruct (@output_names D E X K G _ W _ O P Q (proj1 R) Z L) as [Y [Y0 [Y1 Y2]]].
 exists Y,(Fresh.combine E K),(reset E K b W (RootMaps.transport D E)). split.
 - constructor;[exact C|exact P|exact Q|apply R|apply per_root;apply R|
    exact (@ready_reset D E K _ b W C A H B I)|exact O|exact Y0|exact Y1|exact Y2].
 - split;[apply (recipe_pair B);apply reset_recipe|eapply reset_clean;eauto].
Qed.
