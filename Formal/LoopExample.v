(* The example preceding Section 7.4. Even allowing independent
   equimorphic contexts and arbitrary variable variants, no compatible
   completion can contract the sole vertex of the loop. *)
From Coq Require Import List Arith Lia Permutation.
Require Import Sharing Indexed Terms TermsForward TermBridge LiteralRule StockBridge.
Require ValueRead Interface.
Import ListNotations TermDrag NamedTrees.
Set Implicit Arguments.

Lemma solitary_survivor X G w u (A:verts X=[u])
 (Q:equimorphic X (output G w)) :
 forall i j, live (output G w) i -> live (output G w) j -> i=j.
Proof.
 destruct Q as [h [P _]]. rewrite A in P. intros i j I J.
 pose proof (Permutation_in _ (Permutation_sym P) I) as Y.
 pose proof (Permutation_in _ (Permutation_sym P) J) as Z.
 simpl in Y,Z. intuition congruence.
Qed.

(* The nonvariable head survives. Consequently the left variable and
   every context vertex are wire sources. Compatibility forces the
   right sprout to target a context vertex, which points back to it. *)
Lemma forced_cycle L R C D G H w v k eta f i s j a
 (I:live L i) (F:label L i=inl f)
 (S:live L s) (X:label L s=inr a)
 (J:live R j) (Y:label R j=inr a)
 (Only:forall z, rooted R z -> z=j)
 (A:board_ok L C G w) (B:board_ok R D H v)
 (K:compatible_context L R C D w v k eta)
 (One:forall x y, live (output G w) x -> live (output G w) y -> x=y) :
 False.
Proof.
 destruct A as [U [O [W _]]].
 destruct B as [_ [_ [V [_ [_ Dest]]]]].
 destruct K as [[Perm _] [Spr [Ctx _]]].
 destruct (part_left U i I) as [Gi Fi].
 assert (Keeps:live (output G w) i).
 { apply output_live. split; [exact Gi|]. apply keep_iff.
   destruct (w i) as [t|] eqn:E; [|reflexivity].
   destruct (Wiring.typed (proj1 W) i E) as [_ [[b M] _]].
   change (label G i=inr b) in M. congruence. }
 assert (Bound:forall x, live G x -> w x=None -> i=x).
 { intros x T N. apply One; [exact Keeps|]. apply output_live.
   split; [exact T|now apply keep_iff]. }
 specialize (Spr s j a S J X Y).
 destruct (w s) as [q|] eqn:Lw.
 2:{ pose proof (Bound s (proj1 (part_left U s S)) Lw). congruence. }
 destruct (v j) as [t|] eqn:Vj; [|contradiction].
 destruct Spr as [_ Z].
 pose proof (proj1 (proj2 (bisim_step Z))) as T.
 pose proof (Permutation_in t (Permutation_sym Perm) T) as Image.
 apply in_map_iff in Image. destruct Image as [z [Eq Zc]].
 specialize (Ctx z Zc). rewrite Eq in Ctx.
 destruct (w z) as [b|] eqn:Wz.
 2:{ pose proof (Bound z (proj1 (part_right U z Zc)) Wz). subst z.
     exact (Interface.separate U O i I Zc). }
 simpl in Ctx. pose proof (Only _ (Dest t _ T Ctx)) as Eqj.
 rewrite Eqj in Ctx. apply (Wiring.free (proj1 V) (x:=j)).
 eapply Wiring.hop; [exact Vj|apply Wiring.hit;exact Ctx].
Qed.

Definition fx f x := op f (join (spr x) empty).
Definition loop f := Graph [0] (fun _=>inl f) (fun _=>[0]) (fun _=>0).

Theorem loop_no_step ar f x Y :
 ~ application ar (literal_rule ar (fx f x) (spr x)) (loop f) Y.
Proof.
 intros (L&R&C&D&G&H&w&v&eta&k&Rule&_&_&_&_&_&_&_&_&A&B&K&Q&_).
 apply literal_in_ordinary,ordinary_variants in Rule.
 destruct Rule as (mu&_&g&i&j&_&P&T&_).
 pose proof (enc_in P) as I. pose proof (enc_in T) as J.
 pose proof (just_head T) as Only.
 change (encoded L (fx f (g x)) i) in P.
 change (encoded R (spr (g x)) j) in T.
 destruct P as (l&V&Perm&_). destruct T as (r&Vr&_).
 destruct (@ValueRead.port_exists _ _ _ _ (g x) V (or_introl eq_refl))
   as (s&S&X).
 assert (F:label L i=inl f) by (inversion V; assumption).
 assert (Z:label R j=inr (g x)) by (inversion Vr; assumption).
 eapply forced_cycle; [exact I|exact F|exact (Permutation_in s Perm S)|exact X|
   exact J|exact Z|intros z U;apply Only;exact U|exact A|exact B|exact K|].
 exact (@solitary_survivor (loop f) G w 0 eq_refl Q).
Qed.

Require BalancedBoard.

(* Numbers 0,1,2 denote f, x and the fresh z, respectively. *)
Definition segment f x (l:list nat) :=
 Graph l (fun n=>match n with 0=>inl f | 1=>inr x | _=>inr (S x) end)
         (fun n=>match n with 0=>[1] | _=>[] end)
         (fun n=>match n with 1=>0 | _=>1 end).
Definition left f x := segment f x [0;1].
Definition context f x := segment f x [2].
Definition total f x := segment f x [0;1;2].
Definition wires : board := fun n=>match n with
  | 1=>Some 2 | 2=>Some 0 | _=>None end.
Definition level n := match n with 1=>2 | 2=>1 | _=>0 end.

Lemma wires_decrease i j : Wiring.reaches wires i j -> level j < level i.
Proof.
 assert (A:forall p q, wires p=Some q -> level q < level p).
 { intros [|[|[|p]]] q E; inversion E; simpl;lia. }
 induction 1; [eauto|]. eapply Nat.lt_trans; [exact IHreaches|eauto].
Qed.

Lemma wires_valid f x : Wiring.valid (total f x) wires.
Proof.
 split.
 - constructor.
   + intros [|[|[|p]]] q E; inversion E; simpl.
     * split; [auto|]. split; [exists x;reflexivity|auto].
     * split; [auto|]. split; [exists (S x);reflexivity|auto].
   + intros i Z. pose proof (wires_decrease Z);lia.
 - intros [|[|[|n]]]; simpl; unfold Wiring.load,Wiring.anc; simpl; lia.
Qed.

Lemma left_board_ok f x :
 board_ok (left f x) (context f x) (total f x) wires.
Proof.
 assert (O:graph_ok (total f x)).
 { constructor.
   - change (NoDup [0;1;2]). repeat constructor; simpl; intuition discriminate.
   - intros i j [<-|[<-|[<-|[]]]]; unfold args,live,verts; simpl; intuition.
   - intros i a [<-|[<-|[<-|[]]]];unfold label,args;simpl;intros;congruence. }
 split.
 - split; [apply Permutation_refl|].
   split; intros i I; rewrite map_id;auto.
 - split; [exact O|]. split; [apply wires_valid|]. split.
   + apply BalancedBoard.fixed_targets; [exact O|apply wires_valid|].
     intros i j [<-|[<-|[<-|[]]]] [<-|[<-|[<-|[]]]];unfold label;simpl;intros H;try reflexivity;try discriminate;injection H;lia.
   + split.
     * intros i j [<-|[<-|[]]] M; inversion M;now left.
     * intros i j [<-|[]] M; inversion M. split; [now left|apply Nat.lt_0_succ].
Qed.

Theorem left_extension f x :
 encoded (left f x) (fx f x) 0 /\
 encoded (context f x) (spr (S x)) 2 /\
 board_ok (left f x) (context f x) (total f x) wires /\
 equimorphic (loop f) (output (total f x) wires).
Proof.
 split.
 - exists [0;1]. split.
   + apply branch with (h:=[1]); [reflexivity|reflexivity|].
     change (views (shape (left f x)) (join (spr x) empty) [1] ([1]++[])).
     constructor; constructor; reflexivity.
   + split; [apply Permutation_refl|]. split.
     * repeat constructor; simpl; intuition discriminate.
     * intros v [<-|[<-|[]]]; reflexivity.
 - split.
   + exists [2]. split; [constructor;reflexivity|].
     split; [apply Permutation_refl|]. split.
     * repeat constructor; simpl; intuition discriminate.
     * intros v [<-|[]]; reflexivity.
   + split; [apply left_board_ok|]. exists (fun i=>i).
     split; [apply Permutation_refl|]. intros i [<-|[]];repeat split;reflexivity.
Qed.

(* For the explicit witness there is no completion even if we drop the
   requirement that a residual root map be supplied. *)
Corollary no_completion f x R j D H v k eta :
 encoded R (spr x) j ->
 board_ok R D H v ->
 ~ compatible_context (left f x) R (context f x) D wires v k eta.
Proof.
 intros T B K.
 destruct (left_extension f x) as (P&_&A&Q).
 pose proof (just_head T) as Only. pose proof (enc_in T) as J.
 destruct T as (l&U&_).
 assert (Z:label R j=inr x) by (inversion U;assumption).
 eapply (@forced_cycle _ _ _ _ _ _ _ _ _ _ f 0 1 j x);
   [| | | |exact J|exact Z| |exact A|exact B|exact K|].
 - now left.
 - reflexivity.
 - right;now left.
 - reflexivity.
 - intros z V. apply Only;exact V.
 - exact (@solitary_survivor (loop f) _ _ 0 eq_refl Q).
Qed.
