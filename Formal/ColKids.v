Require Export ColBase ColAddr.
Import ListNotations.
Set Implicit Arguments.
Definition sons Q c (a:addr) :=
 map (fun i=>(fst a,i::snd a)) (seq 0 (length (args Q (cls Q c a)))).
Definition old (x:nat):addr := (x,[]).
Definition kids Q c (a:addr) :=
 match snd a,label Q (fst a) with
 | [],inl _=>map old (args Q (fst a))
 | _,_=>sons Q c a
 end.
Lemma tablenat (l:list nat) : map (fun i=>nth i l 0) (seq 0 (length l))=l.
Proof.
 apply (nth_ext _ _ 0 0);rewrite length_map,length_seq;auto.
 intros i I. rewrite (nth_indep _ _ (nth 0 l 0)) by (rewrite length_map,length_seq;auto).
 rewrite (map_nth (fun i=>nth i l 0) _ 0),seq_nth;auto.
Qed.
Section K.
Context {ar Q E c} (O:object ar Q) (C:classes ar Q E c).
Lemma color_valid a (N:node Q c a):live Q (cls Q c a) /\ c (cls Q c a)=cls Q c a.
Proof.
 induction N as [x X|x p i N IH B I].
 - split;[apply (c_live C);auto|apply (c_id C);auto].
 - set (t:=cls Q c (x,p)) in *.
   change (live Q (nth i (map c (args Q t)) 0) /\ c (nth i (map c (args Q t)) 0)=nth i (map c (args Q t)) 0).
   rewrite (nth_indep _ _ (c 0)) by (rewrite length_map;auto).
   rewrite map_nth. pose proof (closed_args (proj1 O) _ _ (proj1 IH) (nth_In _ 0 I)) as U.
   split;[apply (c_live C);auto|apply (c_id C);auto].
Qed.
Lemma kids_open a (B:opened Q a):kids Q c a=sons Q c a.
Proof.
 unfold opened in B. unfold kids. destruct (snd a), (label Q (fst a));auto.
 destruct B as [F|[b F]];congruence.
Qed.
Lemma has_son x p i (B:opened Q (x,p)) (I:i<length(args Q (cls Q c (x,p)))) :
 In (x,i::p) (kids Q c (x,p)).
Proof.
 rewrite (kids_open B). unfold sons. apply in_map_iff. exists i. split;auto.
 apply in_seq;lia.
Qed.
Lemma kids_live a (N:node Q c a) : forall b,In b (kids Q c a)->node Q c b.
Proof.
 destruct a as [x p]. intros b I. unfold kids in I;cbn [snd fst] in I.
 assert (L:live Q x) by (clear I;remember (x,p) as a;revert x p Heqa;induction N; intros;inversion Heqa;subst;eauto).
 destruct p as [|j p],(label Q x) eqn:D.
 apply in_map_iff in I as [y [<- Y]]. apply base. exact (closed_args (proj1 O) _ _ L Y).
 all: unfold sons in I;apply in_map_iff in I as [k [<- K]];apply in_seq in K;cbn [fst snd];apply grow;[auto|unfold opened;cbn [fst snd];try (left;discriminate);right;eauto|lia].
Qed.
Lemma sons_color a : map (cls Q c) (sons Q c a)=map c (args Q (cls Q c a)).
Proof.
 unfold sons;rewrite map_map. change
 (map (fun i=>nth i (map c (args Q (cls Q c a))) 0) (seq 0 (length (args Q (cls Q c a))))=map c (args Q (cls Q c a))).
 rewrite <- (length_map c (args Q (cls Q c a))). apply tablenat.
Qed.
Lemma kids_color a (N:node Q c a):map (cls Q c) (kids Q c a)=map c (args Q (cls Q c a)).
Proof.
 destruct a as [x p]. unfold kids;cbn [snd fst].
 destruct p,(label Q x) eqn:D;try apply sons_color.
 inversion N;subst. rewrite map_map. symmetry. exact (proj2 (c_op C (conj H0 (ex_intro _ _ D)))).
Qed.
End K.
