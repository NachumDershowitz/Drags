From Coq Require Import List Arith Bool.
Require Import Sharing Indexed ChurchRosser Interface.
Set Implicit Arguments.
Definition toll G a :=
 length (filter (fun x=>if tag_eq (label G x) (inr a) then true else false) (Wiring.heads G)).
Definition free (mask:nat->bool) (D:named) :=
 forall x a,rooted D x -> label D x=inr a -> mask a=false.
Definition raw (rules:Rel named) D E := exists L R,rules L R /\ plug L R D E.
Definition link (rules:Rel named) (mask:nat->bool) (D E:named) :=
 indexed D E \/ (raw rules D E /\ (forall a,mask a=true -> toll D a=toll E a)).
Definition travel (rules:Rel named) mask D E :=
 free mask D /\ free mask E /\
 convert (fun X Y=>free mask X /\ free mask Y /\ link rules mask X Y) D E.
Definition distinct_roots (D K:named) :=
 forall x y,rooted D x -> rooted K y -> name D x<>name K y.
Definition provides (D P:named) :=
 (forall x,live D x -> exists y,bisim D P x y) /\
 (forall x,rooted D x -> exists y,mates D P x y /\ bisim D P x y).
Definition together (D K P:named) :=
 provides D P /\ provides K P /\
 (forall y,live P y -> (exists x,bisim D P x y) \/ (exists x,bisim K P x y)) /\
 (forall y,rooted P y -> (exists x,mates D P x y) \/ (exists x,mates K P x y)).
Definition can_sum :=
 forall D K,distinct_roots D K -> exists P,together D K P.
Definition weakening rules :=
 forall mask D E K P Q,
 travel rules mask D E -> free mask K -> distinct_roots D K ->
 together D K P -> together E K Q -> travel rules mask P Q.
Definition hygiene rules :=
 forall (m n:nat->bool) (l:list nat) (D E:named),
 (forall a,m a=true -> n a=true) ->
 (forall a,n a=true -> m a=false -> In a l /\ ~occurs D a /\ ~occurs E a) ->
 travel rules m D E -> travel rules n D E.
