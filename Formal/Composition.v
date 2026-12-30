(* Composition part of Lemma 91 on finite drags. *)
From Coq Require Import List Arith.
Require Import Sharing Indexed Interface Frames Single Draw Inner Stack StackSound StackProject.
Set Implicit Arguments.
Lemma present D E X Y : face D E -> framed D E X Y ->
 exists f,supported f D /\ drawn f D X /\ drawn f E Y.
Proof.
 intros F H. destruct H as [|f P Q H S A U V].
 - exact (identity_pair F).
 - exists f;auto.
Qed.
Theorem composite : composition_obligation.
Proof.
 intros D E P Q X Y F B H.
 destruct (present (interface_products F B) H) as [g [T [J J']]].
 destruct (inner F B) as [f [_ [S I]]].
 destruct (tags F) as [L [A A']].
 assert (W:family_draw f D P).
 { intros i R. destruct (I i R) as [U [V [M [_ [N _]]]]]. exists U;auto. }
 assert (W':family_draw f E Q).
 { intros i R. destruct (I i R) as [U [V [_ [M [_ N]]]]]. exists V;auto. }
 pose proof (stack_sound A W (plan_sound J)) as O.
 destruct (plan_drawn O) as [U M]. destruct (plan_available O F) as [V N].
 exists U,V. split.
 - eapply drawing; [exact F|exact (stack_supported A W S T)|exact (plan_available O)|exact M|exact N].
 - split;[exact (stack_indexed A W J M)|exact (stack_indexed A' W' J' N)].
Qed.
