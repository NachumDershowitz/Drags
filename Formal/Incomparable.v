(* Immediately before Lemma 15. In f(f(a,a),f(a,a)), identify the two
   occurrences of a in the first argument (true) or the second (false).
   Vertices 0,1,2 carry f and 3,4,5 carry a. *)
From Coq Require Import List Arith.
Require Import Sharing Category Indexed RootMaps DecideIndexed.
Import ListNotations.
Set Implicit Arguments.

Definition arity n := match n with 0=>2 | _=>0 end.
Definition example (b:bool) :=
 Graph [0;1;2;3;4;5]
   (fun n => match n with 0|1|2 => inl 0 | _ => inl 1 end)
   (fun n => match n with
    | 0 => [1;2]
    | 1 => if b then [3;3] else [3;4]
    | 2 => if b then [4;5] else [5;5]
    | _ => [] end)
   (fun n => match n with 0=>1 | _=>0 end).

Lemma example_ok b : graph_ok (example b).
Proof.
 constructor.
 - change (NoDup [0;1;2;3;4;5]).
   repeat constructor; simpl; intuition discriminate.
 - intros x y _. unfold args,live,verts.
   destruct x as [|[|[|x]]], b; simpl; intuition.
 - intros [|[|[|x]]] a _ K; discriminate.
Qed.

Theorem valid_example b :
 object arity (example b) /\ Wiring.Good arity (example b).
Proof.
 pose proof (example_ok b) as G. split.
 - split; [exact G|]. split.
   + intros [|[|[|x]]] a _ K; inversion K;destruct b;reflexivity.
   + intros x X. left. split; [exact X|].
     destruct x as [|[|[|x]]]; eexists; reflexivity.
 - constructor; [exact (once G)| |exact (closed_args G)].
   intros [|[|[|x]]] _; destruct b;reflexivity.
Qed.

Definition named_example b := @Named (example b) (fun n=>n)
 (example_ok b) (fun x y _ _ E=>E).

Lemma equal_by_sharing : sharing (example true) (example false).
Proof.
 apply (@forget_index (named_example true) (named_example false)).
 apply indexedb_spec. vm_compute. reflexivity.
Qed.

Lemma f_nodes b x : x=0 \/ x=1 \/ x=2 -> internal (example b) x.
Proof.
 intros [-> | [-> | ->]];split;try (exists 0;reflexivity);
   unfold live,verts;simpl;auto.
Qed.

(* The outer f is the only f with an f as its first child, so any
   morphism must fix it and hence also its two ordered children. *)
Lemma forced_images b c h (A:arrow (example b) (example c) h) :
 cv h 0=0 /\ cv h 1=1 /\ cv h 2=2.
Proof.
 destruct (v_internal A (@f_nodes b 0 (or_introl eq_refl))) as [F K].
 pose proof (proj1 (v_internal A (@f_nodes b 1 (or_intror (or_introl eq_refl))))) as L.
 change (args (example c) (cv h 0)=[cv h 1;cv h 2]) in K.
 destruct (cv h 0) as [|[|[|z]]].
 - change ([1;2]=[cv h 1;cv h 2]) in K. inversion K;auto.
 - destruct c; simpl in K;injection K as E _;rewrite <-E in L;discriminate.
 - destruct c; simpl in K;injection K as E _;rewrite <-E in L;discriminate.
 - discriminate F.
Qed.

Lemma no_arrow b h : ~ arrow (example b) (example (negb b)) h.
Proof.
 intro A. destruct (forced_images A) as [_ [J K]].
 pose proof (proj2 (v_internal A (@f_nodes b 1 (or_intror (or_introl eq_refl))))) as P.
 pose proof (proj2 (v_internal A (@f_nodes b 2 (or_intror (or_intror eq_refl))))) as Q.
 rewrite J in P. rewrite K in Q.
 destruct b.
 - change ([3;4]=[cv h 3;cv h 3]) in P. congruence.
 - change ([4;5]=[cv h 5;cv h 5]) in Q. congruence.
Qed.

Theorem incomparable :
 sharing (example true) (example false) /\
 ~ (exists h, arrow (example true) (example false) h) /\
 ~ (exists h, arrow (example false) (example true) h).
Proof.
 split; [exact equal_by_sharing|]. split; intros [h A].
 - exact (@no_arrow true h A).
 - exact (@no_arrow false h A).
Qed.
