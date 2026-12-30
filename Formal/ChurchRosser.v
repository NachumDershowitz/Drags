(* Section 7.4 after transport of root names. One state carries the
   names of its rooted vertices. No bound on the cardinality of rules.
   The last theorem is a transfer theorem. Its frame obligations are
   explicit parameters, they must still be met for the drag construction. *)
From Coq Require Import List.
Require Import Covers.
Import ListNotations.
Set Implicit Arguments.
Definition Rel (A:Type) := A -> A -> Prop.
Inductive path {A} (r:Rel A) : Rel A :=
| stay x : path r x x
| go x y z : r x y -> path r y z -> path r x z.
Definition converse_union {A} (r:Rel A) : Rel A := fun x y=>r x y \/ r y x.
Definition convert {A} (r:Rel A) := path (converse_union r).
Definition joinable {A} (r:Rel A) : Rel A :=
 fun x y=>exists z, path r x z /\ path r y z.
Definition confluent {A} (r:Rel A) := forall x p q, path r x p -> path r x q -> joinable r p q.
Lemma chain {A} (r:Rel A) x y z : path r x y -> path r y z -> path r x z.
Proof. intros P Q; induction P; eauto using go. Qed.
Lemma one_step {A} (r:Rel A) x y : r x y -> path r x y.
Proof. eauto using go,stay. Qed.
Lemma conv_sym {A} (r:Rel A) x y : convert r x y -> convert r y x.
Proof.
 induction 1; [constructor|]. eapply chain; [eassumption|].
 apply one_step. unfold converse_union in *; tauto.
Qed.
Lemma paths_convert {A} (r:Rel A) x y : path r x y -> convert r x y.
Proof. induction 1; [constructor|eapply go; [left;eassumption|assumption]]. Qed.
Lemma join_convert {A} (r:Rel A) x y : joinable r x y -> convert r x y.
Proof.
 intros [z [U V]]. eapply chain;[apply paths_convert;exact U|].
 apply conv_sym,paths_convert; exact V.
Qed.
Lemma join_trans {A} (r:Rel A) (C:confluent r) x y z :
 joinable r x y -> joinable r y z -> joinable r x z.
Proof.
 intros [p [U V]] [q [W D]]. destruct (C y p q V W) as [m [P Q]].
 exists m; split; eauto using chain.
Qed.
Theorem confluence_join {A} (r:Rel A) (C:confluent r) x y :
 convert r x y <-> joinable r x y.
Proof.
 split; [|apply join_convert]. induction 1.
 - exists x; split; constructor.
 - eapply join_trans; [exact C| |exact IHpath]. destruct H as [B|B].
   + exists y; split; eauto using one_step,stay.
   + exists x; split; eauto using one_step,stay.
Qed.

(* U is any finite list with distinct identifiers. [tiny] states the
   conversion requirements only for the minimal tests. *)
Record experiment := {
 universe : list nat; pos : list nat; hits : nat->nat->bool; eligible : list nat;
 change : Rel (list (nat*bool))
}.
Definition usable e :=
 stable (universe e) (change e) /\ NoDup (universe e) /\
 incl (eligible e) (universe e) /\ NoDup (eligible e) /\
 covers (pos e) (hits e) (eligible e).
Definition tiny e :=
 match pos e with
 | [] => forall c, In c (universe e) -> converts (change e) [c]
 | _ => forall b, incl b (eligible e) -> NoDup b -> minimal (pos e) (hits e) b ->
   length b <= length (pos e) -> converts (change e) b /\
   forall c, In c (universe e) -> ~ In c b ->
    length (c::b)<=S (length (pos e)) -> converts (change e) (c::b)
 end.
Theorem all_copies e : usable e -> tiny e -> converts (change e) (universe e).
Proof.
 intros [S [D [I [N C]]]] T. unfold tiny in T.
 destruct (pos e) eqn:E.
 - apply (singletons S);auto. split;auto;apply incl_refl.
 - eapply cover_conversion; [exact S|exact D|exact I|exact C| |exact N].
   exact T.
Qed.

Section Named.
Context {A:Type}.
(* Equimorphisms, indexed sharing, common extensions, equations and
   rules respectively. A common extension is a pair of output operations
   related by compatible boards and a specified residual correspondence. *)
Variables iso sh : Rel A.
Variable extend : A -> A -> A -> A -> Prop.
Variables eqns rules : Rel A.
Inductive cong : Rel A :=
| gen x y : eqns x y -> cong x y
| repr x y : sh x y -> cong x y
| rename x y : iso x y -> cong x y
| refl x : cong x x
| sym x y : cong x y -> cong y x
| trans x y z : cong x y -> cong y z -> cong x z
| context x y u v : cong x y -> extend x y u v -> cong u v.
Definition step (r:Rel A) : Rel A := fun x y =>
 sh x y \/ exists l k u v, r l k /\ extend l k u v /\ iso x u /\ iso y v.
Definition joins (r:Rel A) : Rel A := fun x y =>
 exists p q, path (step r) x p /\ path (step r) y q /\ sh p q.
Lemma sound_link (sound:forall l k,rules l k -> cong l k) x y :
 step rules x y -> cong x y.
Proof.
 intros [S|[l [k [u [v [R [B [L H]]]]]]]]; [apply repr;auto|].
 eapply trans; [apply rename;exact L|]. eapply trans.
 - eapply context; [apply sound;exact R|exact B].
 - apply sym, rename;exact H.
Qed.
Lemma sound_path (sound:forall l k,rules l k -> cong l k) x y :
 path (step rules) x y -> cong x y.
Proof. induction 1; eauto using sound_link,trans,refl. Qed.
Theorem lemma90 (sound:forall l k,rules l k -> cong l k) x y :
 joins rules x y -> cong x y.
Proof.
 intros [p [q [L [R M]]]]. eapply trans; [apply (sound_path sound L)|].
 eapply trans; [exact (repr M)|apply sym;exact (sound_path sound R)].
Qed.

(* A test conversion has intermediate states beyond the lists recording
   its ends. [attach] is allowed to depend on the current state, which
   matters when a change of sharing changes a parameter's demand. *)
Record realization (e:experiment) (left right:A) : Type := {
 raw : Type;
 link : Rel raw;
 assemble : list (nat*bool) -> raw;
 attach : raw -> A;
 decode : forall a b, change e a b -> convert link (assemble a) (assemble b);
 lift_one : forall p q, link p q -> step rules (attach p) (attach q);
 at_left : sh left (attach (assemble (side false (universe e))));
 at_right : sh right (attach (assemble (side true (universe e))))
}.
Lemma attach_conversion e u v (M:realization e u v) :
 usable e -> tiny e -> convert (step rules) u v.
Proof.
 intros U T. destruct M as [B R f g D L X Y].
 assert (K:forall x y,convert R x y -> convert (step rules) (g x) (g y)).
 { intros x y P. induction P; [constructor|]. eapply go; [|exact IHP].
   destruct H as [Q|Q];[left|right];apply L;auto. }
 eapply chain; [apply one_step;left;left;exact X|].
 eapply chain; [|apply one_step;right;left;exact Y].
 apply K,D,all_copies; auto.
Qed.

(* These obligations isolate the graph-specific content of the proof.
   [frame] represents the two outputs of a supported list. *)
Variables interface : Rel A.
Variable frame : A -> A -> A -> A -> Prop.
Variable scale : A -> (nat->nat) -> Prop.
Variable tests : A -> A -> (nat->nat) -> experiment -> Prop.
Definition tested x y := interface x y /\ exists q, scale x q /\ forall e, tests x y q e -> tiny e.
Definition secure x y := interface x y /\
 forall u v, frame x y u v -> convert (step rules) u v.
Record frame_laws : Prop := {
 iface_refl : forall x, interface x x;
 iface_sym : forall x y, interface x y -> interface y x;
 iface_trans : forall x y z, interface x y -> interface y z -> interface x z;
 iface_sh : forall x y, sh x y -> interface x y;
 iso_sh : forall x y, iso x y -> sh x y;
 sh_refl : forall x, sh x x;
 sh_sym : forall x y, sh x y -> sh y x;
 iface_ext : forall x y u v, interface x y -> extend x y u v -> interface u v;
 frame_id : forall x y, interface x y -> frame x y x y;
 frame_rev : forall x y u v, frame x y u v -> frame y x v u;
 frame_middle : forall x y z u v, interface x y -> interface y z ->
   frame x z u v -> exists t, frame x y u t /\ frame y z t v;
 frame_sh : forall x y u v, sh x y -> frame x y u v -> sh u v;
 frame_compose : forall x y u v p q, interface x y -> extend x y u v ->
   frame u v p q -> exists l r, frame x y l r /\ sh p l /\ sh q r;
 frame_cut : forall x y u v q, interface x y -> frame x y u v -> scale x q ->
   exists e, tests x y q e /\ usable e /\ inhabited (realization e u v)
}.
Variable laws : frame_laws.
Lemma secure_sh x y : sh x y -> secure x y.
Proof.
 intro S. split; [apply (iface_sh laws);auto|].
 intros u v B. apply one_step. left;left. exact (frame_sh laws S B).
Qed.
Lemma secure_sym x y : secure x y -> secure y x.
Proof.
 intros [I C]; split; [apply (iface_sym laws);auto|].
 intros u v B. apply conv_sym, C. apply (frame_rev laws);auto.
Qed.
Lemma secure_trans x y z : secure x y -> secure y z -> secure x z.
Proof.
 intros [I C] [J D]; split; [eapply (iface_trans laws);eauto|].
 intros u v B. destruct (frame_middle laws I J B) as [t [E F]].
 eapply chain; [apply C;exact E|apply D;exact F].
Qed.
Lemma secure_context x y u v : secure x y -> extend x y u v -> secure u v.
Proof.
 intros [I C] E. split; [exact (iface_ext laws I E)|].
 intros p q B. destruct (frame_compose laws I E B) as [l [r [F [L R]]]].
 eapply chain; [apply one_step;left;left;exact L|].
 eapply chain; [apply C;exact F|apply one_step;right;left;exact R].
Qed.
Lemma secure_test x y : tested x y -> secure x y.
Proof.
 intros [I [q [H T]]];split; auto. intros u v B.
 destruct (frame_cut laws I B H) as [e [F [U [M]]]].
 apply (attach_conversion M U (T _ F)).
Qed.
Lemma secure_link x y : step (fun l k=>rules l k /\ tested l k) x y -> secure x y.
Proof.
 intros [S|[l [k [u [v [[_ T] [B [L H]]]]]]]]; [apply secure_sh;auto|].
 eapply secure_trans; [apply secure_sh;exact (iso_sh laws L)|].
 eapply secure_trans; [eapply secure_context; [apply secure_test;exact T|exact B]|].
 apply secure_sym,secure_sh. exact (iso_sh laws H).
Qed.
Lemma secure_rules x y : convert (step (fun l k=>rules l k /\ tested l k)) x y -> secure x y.
Proof.
 induction 1; [apply secure_sh, (sh_refl laws)|].
 eapply secure_trans; [|exact IHpath]. destruct H; [|apply secure_sym];apply secure_link;auto.
Qed.
Definition presents := forall x y, eqns x y ->
 tested x y \/ convert (step (fun l k=>rules l k /\ tested l k)) x y.
Lemma embedded (P:presents) x y : cong x y -> secure x y.
Proof.
 induction 1.
 - destruct (P x y H); [apply secure_test|apply secure_rules];auto.
 - apply secure_sh;auto.
 - apply secure_sh,(iso_sh laws);auto.
 - apply secure_sh,(sh_refl laws).
 - apply secure_sym;auto.
 - eapply secure_trans;eauto.
 - eapply secure_context;eauto.
Qed.
Definition modulo_confluence := forall x p q, path (step rules) x p ->
 path (step rules) x q -> joins rules p q.
Lemma modulo_paths (C:modulo_confluence) : confluent (step rules).
Proof.
 intros x p q P Q. destruct (C x p q P Q) as [u [v [L [R S]]]].
 exists v; split;auto. eapply chain;[exact L|apply one_step;left;auto].
Qed.
Theorem lemma91_transfer (C:modulo_confluence) (P:presents) x y : cong x y -> joins rules x y.
Proof.
 intro E. destruct (embedded P E) as [I S].
 destruct (proj1 (confluence_join (modulo_paths C) x y) (S _ _ (frame_id laws I)))
   as [z [U V]]. exists z,z. split;auto. split;auto. apply (sh_refl laws).
Qed.
Theorem theorem89_transfer (C:modulo_confluence) (P:presents)
 (sound:forall l k,rules l k -> cong l k) x y : cong x y <-> joins rules x y.
Proof. split; [apply lemma91_transfer|apply lemma90];auto. Qed.
End Named.
