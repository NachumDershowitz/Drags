(* Simultaneous injective relabeling of the root names of two drags.
   Output renaming changes the domain of the common register. Input
   renaming changes the destinations selected in that register and in
   the edges of the frame. These changes are independent. *)
From Coq Require Import List Arith Lia Bool.
Require Import Sharing Indexed Interface Frames Single Stack
 Occurrence89 OccurrenceRelabel.
Set Implicit Arguments.

Definition number (nmap:nat->nat) (I:forall x y,nmap x=nmap y->x=y) (D:named) : named :=
 @Named (graph_of D) (fun x=>nmap (name D x)) (well D)
  (fun x y X Y U=>distinct D X Y (I _ _ U)).
Arguments number {nmap} I D.

Section Numbering.
Context {nmap:nat->nat} (I:forall x y,nmap x=nmap y->x=y).
Lemma number_mates D E x y :
 mates (number I D) (number I E) x y <-> mates D E x y.
Proof.
 split;intros [X [Y [A B]]];split;[exact X| |exact X|];split;[exact Y| |exact Y|];
 split;[exact (I A)|exact B|exact (f_equal nmap A)|exact B].
Qed.
Lemma number_aligned D E :
 aligned (number I D) (number I E) <-> aligned D E.
Proof.
 split;intros [U V];split;intros x X;
 [destruct (U x X) as [y Y]|destruct (V x X) as [y Y]|
  destruct (U x X) as [y Y]|destruct (V x X) as [y Y]];
 exists y;now apply number_mates.
Qed.
Theorem number_face D E : face (number I D) (number I E) <-> face D E.
Proof.
 unfold face. rewrite number_aligned. split;intros [A [B [C K]]];
 split;[exact A| |exact A|]; split;[exact B| |exact B|];split;[exact C| |exact C|];
 intros x y M a;apply (K x y);now apply number_mates.
Qed.
Theorem number_indexed D E : indexed (number I D) (number I E) <-> indexed D E.
Proof.
 unfold indexed. rewrite number_aligned. split;intros [A [B K]];
 split;[exact A| |exact A|];split;[exact B| |exact B|];
 intros x y M;apply (K x y);now apply number_mates.
Qed.

(* All register names occur at rooted vertices of any output, including
   one merely indexed-equivalent to a literal drawing. *)
Definition all_numbers (D:named) := map (name D) (verts D).
Lemma listed_register f L D (A:family_draw f L D) n a k
 (H:register f n=Some (a,k)) : In n (all_numbers D).
Proof.
 destruct (A _ (nonempty f)) as [U [[c [B _]] J]].
 destruct (root_in B _ H) as [_ [V [T _]]].
 destruct (proj2 (proj1 (proj2 J)) _ V) as [x [[X _] [_ [Y _]]]].
 unfold all_numbers. rewrite <-T,<-Y. now apply in_map.
Qed.

Section Output.
Variable l:list nat.
Let r:=back_on nmap l.
Definition number_register (g:plan) m :=
 if nmap (r m) =? m then register g (r m) else None.
Definition output_plan (g:plan) :=
 @Build_plan (count g) (nonempty g) (remove_label g) (outside g) (mark g)
 (successors g) (redirect g) (number_register g).
Definition domain_of (g:plan) :=
 forall n a k, register g n=Some (a,k) -> In n l.
Lemma register_forward g (F:domain_of g) n a k (H:register g n=Some (a,k)) :
 register (output_plan g) (nmap n)=Some (a,k).
Proof.
 unfold output_plan;cbn [register]. unfold number_register.
 assert (R:r (nmap n)=n) by (apply back_on_spec;[exact I|eapply F;eauto]).
 now rewrite R,Nat.eqb_refl.
Qed.
Lemma register_backward g n a k (H:register (output_plan g) n=Some (a,k)) :
 register g (r n)=Some (a,k) /\ nmap (r n)=n.
Proof.
 change (number_register g n=Some (a,k)) in H. unfold number_register in H.
 destruct (nmap (r n) =? n) eqn:K;[split;auto;now apply Nat.eqb_eq|discriminate].
Qed.
Lemma output_support g L (S:supported g L) (F:domain_of g) :
 supported (output_plan g) L.
Proof.
 intros x X V. destruct (S x X V) as [[n H]|H];[left|right;exact H].
 exists (nmap n). apply register_forward;auto.
Qed.
Lemma output_draw g L D (A:drawn g L D) (F:domain_of g) :
 drawn (output_plan g) L (number I D).
Proof.
 destruct A as [c [R [M N]]]. exists c. split.
 - constructor.
   + exact (owner_ok R).
   + exact (used R).
   + exact (inside_data R).
   + exact (outside_data R).
   + exact (exhaustive R).
   + intros u U. destruct (root_out R U) as [a [X Y]].
     exists a;split;[exact (register_forward F _ X)|exact Y].
   + intros n a k H. destruct (register_backward g n H) as [Z T].
     destruct (root_in R _ Z) as [V [X [J K]]].
     split;[exact V|]. split;[exact X|]. split;[|exact K].
     change (nmap (name D (locate c 0 a))=n). now rewrite J.
 - split;[exact M|]. intros n i k H. destruct (register_backward g n H) as [Z _].
   exact (@N _ _ _ Z).
Qed.
Lemma output_family g L D (A:family_draw g L D) (F:domain_of g) :
 family_draw (output_plan g) L (number I D).
Proof.
 intros i H. destruct (A i H) as [U [X Y]]. exists (number I U).
 split;[exact (output_draw X F)|now apply number_indexed].
Qed.
End Output.

Theorem renumber_output L R D E : inner_plan L R D E ->
 inner_plan L R (number I D) (number I E).
Proof.
 intros [g [S [A B]]]. assert (H:domain_of (all_numbers D) g).
 { intros n a k N. exact (listed_register A n N). }
 exists (output_plan (all_numbers D) g). split.
 - exact (output_support S H).
 - split;[exact (output_family A H)|exact (output_family B H)].
Qed.
End Numbering.

Section Inputs.
Context {nmap:nat->nat} (I:forall x y,nmap x=nmap y->x=y).
Definition new_address (a:address) : address :=
 match a with inl n=>inl (nmap n)|inr z=>inr z end.
Definition input_plan (g:plan) :=
 @Build_plan (count g) (nonempty g) (remove_label g) (outside g) (mark g)
   (fun i z=>map new_address (successors g i z))
   (fun i b=>new_address (redirect g i b))
   (fun n=>option_map (fun p=>(new_address (fst p),snd p)) (register g n)).
Lemma new_register g n a k (H:register g n=Some (a,k)) :
 register (input_plan g) n=Some (new_address a,k).
Proof. cbn [input_plan register]. now rewrite H. Qed.
Lemma old_register g n a k (H:register (input_plan g) n=Some (a,k)) :
 exists b, register g n=Some (b,k) /\ a=new_address b.
Proof.
 cbn [input_plan register] in H.
 destruct (register g n) as [[b j]|] eqn:J;[|discriminate].
 inversion H;subst. exists b;auto.
Qed.
Lemma input_support g L (S:supported g L) : supported (input_plan g) (number I L).
Proof.
 intros x X V. destruct (S x X V) as [[n H]|[i [T [[z [Z W]]|[b [B [N M]]]]]]].
 - left. exists n. exact (new_register g _ H).
 - right. exists i. split;[exact T|]. left. exists z. split;[exact Z|].
   exact (in_map new_address _ _ W).
 - right. exists i. split;[exact T|]. right. exists b. split;[exact B|].
   split;[exact N|]. exact (f_equal new_address M).
Qed.
Lemma input_valid g L i a (V:valid_address g L i a) :
 valid_address (input_plan g) (number I L) i (new_address a).
Proof.
 destruct a as [n|z];[|exact V]. destruct V as [x [X [T K]]].
 exists x. exact (conj X (conj (f_equal nmap T) K)).
Qed.

Section Side.
Variables (L:named) (c:chart).
Definition changed_chart := Build_chart (copy c) (extra c)
  (fun n=>owner c (back_on nmap (all_numbers L) n)).
Lemma old_owner x (X:rooted L x) :
 owner changed_chart (name (number I L) x)=owner c (name L x).
Proof.
 change (owner c (back_on nmap (all_numbers L) (nmap (name L x)))=owner c (name L x)).
 rewrite back_on_spec;[reflexivity|exact I|apply in_map;exact (proj1 X)].
Qed.
Lemma old_address g i a (V:valid_address g L i a) :
 locate changed_chart i (new_address a)=locate c i a.
Proof.
 destruct a as [n|z];[|reflexivity]. destruct V as [x [X [<- _]]].
 change (copy c i (owner changed_chart (name (number I L) x))=copy c i (owner c (name L x))).
 now rewrite old_owner.
Qed.
Lemma input_render g D (A:renders g L D c) :
 renders (input_plan g) (number I L) D changed_chart.
Proof.
 constructor.
 - intros x X. rewrite old_owner by exact X. exact (owner_ok A X).
 - intros i a H P K. apply input_valid. exact (@used _ _ _ _ A i a H P K).
 - intros i x H X K. destruct (inside_data A x H X K) as [V [Z R]].
   split;[exact V|]. split;[exact Z|]. change (args D (copy c i x)=
     map (route (input_plan g) (number I L) changed_chart i) (args L x)).
   rewrite R. apply map_ext_in;intros y Y.
   unfold route. change (label (number I L) y) with (label L y).
   cbn [input_plan remove_label redirect].
   destruct (label L y) as [h|a] eqn:T;[reflexivity|].
   destruct (remove_label g a) eqn:E;[|reflexivity]. symmetry.
   apply (old_address g i _). apply (used A);auto.
   exists y;split;[exact (on_arg L x y X Y)|exact T].
 - intros i z H Z. destruct (outside_data A z H Z) as [V [K [R T]]].
   split;[exact V|]. split;[exact K|]. split.
   + change (args D (extra c i z)=map (locate changed_chart i)
              (map new_address (successors g i z))).
     rewrite R,map_map. apply map_ext_in. intros a U. symmetry.
     exact (old_address _ _ _ (T _ U)).
   + intros a U. apply in_map_iff in U. destruct U as [b [<- W]].
     apply input_valid,T;auto.
 - exact (exhaustive A).
 - intros x X. destruct (root_out A X) as [a [H K]].
   exists (new_address a). split;[exact (new_register g _ H)|].
   now rewrite (old_address _ _ _ (proj1 (root_in A _ H))).
 - intros n a k H. destruct (old_register g n H) as [b [T ->]].
   destruct (root_in A _ T) as [V M]. split;[now apply input_valid|].
   now rewrite (old_address _ _ _ V).
Qed.
End Side.

Lemma input_draw g L D (A:drawn g L D) : drawn (input_plan g) (number I L) D.
Proof.
 destruct A as [c [R [M N]]]. exists (changed_chart L c).
 split;[exact (input_render R)|]. split;[exact M|].
 intros n j k H. destruct (old_register g n H) as [[m|z] [T U]];[|discriminate].
 destruct (@N n m k T) as [x [X [V W]]]. exists x.
 split;[exact X|]. split;[|exact W].
 change (nmap (name L x)=j). rewrite V. inversion U;auto.
Qed.
Lemma input_family g L D (A:family_draw g L D) :
 family_draw (input_plan g) (number I L) D.
Proof.
 intros i H. destruct (A i H) as [U [X Y]].
 exists U. split;[exact (input_draw X)|exact Y].
Qed.
Theorem renumber_input L R D E : inner_plan L R D E ->
 inner_plan (number I L) (number I R) D E.
Proof.
 intros [g [S [A B]]]. exists (input_plan g).
 split;[exact (input_support S)|]. split;[exact (input_family A)|exact (input_family B)].
Qed.
End Inputs.
