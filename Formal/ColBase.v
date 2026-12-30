From Coq Require Export List Arith Bool Lia.
Require Export Sharing Category Matching Reconstruction PushoutPaths CategoryPlusColimit CategoryPlusCycle.
Import ListNotations.
Set Implicit Arguments.

Definition arrows := list (nat*nat*cmap).
Definition given (ds:arrows) i j a := In (i,j,a) ds.
Definition dv := (nat*nat)%type.
Definition dp := (nat*pin)%type.
Definition vin (J:list nat) (A:nat->graph) (u:dv) :=
 In (fst u) J /\ live (A (fst u)) (snd u).
Definition pinin (J:list nat) (A:nat->graph) (p:dp) :=
 In (fst p) J /\ valid (A (fst p)) (snd p).
Definition taghead (A:nat->graph) (p:dp) := (fst p,head (A (fst p)) (snd p)).
Definition vm (f:family) (u:dv) := cv (f (fst u)) (snd u).
Definition pm (f:family) (p:dp) := ci (f (fst p)) (snd p).
Definition okds J A ds := forall i j a, given ds i j a ->
 In i J /\ In j J /\ arrow (A i) (A j) a.
Definition okobjs ar (J:list nat) A := forall i,In i J->object ar (A i).

Record rigid (G H:graph) (f:cmap) : Prop := {
 rv : forall x, live G x -> live H (cv f x);
 ri : forall x, internal G x ->
    label H (cv f x) = label G x /\ args H (cv f x)=map (cv f) (args G x);
 re : forall u i, valid G (Iedge u i) -> ci f (Iedge u i)=Iedge (cv f u) i;
 rp : forall j, valid G j -> valid H (ci f j);
 rh : forall j, valid G j -> head H (ci f j) = cv f (head G j)
}.
Record eqtable {X:Type} (validX:X->Prop) (b:X->X->bool) : Prop := {
 eq_self:forall x,validX x->b x x=true;
 eq_rev:forall x y,validX x->validX y->b x y=true->b y x=true;
 eq_cat:forall x y z,validX x->validX y->validX z->b x y=true->b y z=true->b x z=true
}.
Section Closures.
Variable ar:nat->nat.
Variable J:list nat.
Variable A:nat->graph.
Variable ds:arrows.
Variable b:dv->dv->bool.
Variable e:dp->dp->bool.
Record rigid_closed : Prop := {
 veq : eqtable (vin J A) b;
 peq : eqtable (pinin J A) e;
 along_v : forall i j a, given ds i j a -> forall x,live (A i) x-> b (i,x) (j,cv a x)=true;
 along_p : forall i j a, given ds i j a -> forall p,valid (A i) p-> e (i,p) (j,ci a p)=true;
 glue_heads : forall p q,pinin J A p->pinin J A q->e p q=true->b (taghead A p) (taghead A q)=true;
 glue_edges : forall i x k j y l,pinin J A (i,Iedge x k)->pinin J A (j,Iedge y l)->
    e (i,Iedge x k) (j,Iedge y l)=true-> k=l /\ b (i,x) (j,y)=true;
 glue_ops : forall i x j y,In i J->In j J->internal (A i) x->internal (A j) y->
   b (i,x) (j,y)=true-> label (A i) x=label (A j) y /\
   forall k,k<length (args (A i) x)->e (i,Iedge x k) (j,Iedge y k)=true
}.
Definition forced := forall H f,cone ar J A (given ds) H f ->
 (forall x y,vin J A x->vin J A y->b x y=true->vm f x=vm f y) /\
 (forall x y,pinin J A x->pinin J A y->e x y=true->pm f x=pm f y).
Record quotient (Q:graph) (g:family) : Prop := {
 qo:object ar Q;
 qa:forall i,In i J->rigid (A i) Q (g i);
 qv:forall x y,vin J A x->vin J A y->(vm g x=vm g y <-> b x y=true);
 qp:forall x y,pinin J A x->pinin J A y->(pm g x=pm g y <-> e x y=true);
 qcover:forall x,live Q x->exists u,vin J A u /\ vm g u=x;
 qroot:forall x k,valid Q (Iroot x k)->exists p,pinin J A p /\ pm g p=Iroot x k;
 qop:forall x,internal Q x->exists i y,In i J /\ internal (A i) y /\ cv (g i) y=x;
 qfree:forall x y a,live Q x->live Q y->label Q x=inr a->label Q y=inr a->x=y
}.
End Closures.

Definition equations (G:graph) (E:list (nat*nat)) :=
 forall x y, In (x,y) E ->live G x /\ live G y.
Definition respects (E:list (nat*nat)) (H:graph) (m:cmap) :=
 forall x y,In (x,y) E->bisim H H (cv m x) (cv m y).
Definition Tgraph (Q:graph) (c:nat->nat) :=
 Graph (nodup Nat.eq_dec (map c (verts Q))) (label Q) (fun x=>map c (args Q x)) (roots Q).
Record classes (ar:nat->nat) (Q:graph) (E:list (nat*nat)) (c:nat->nat) : Prop := {
 c_live : forall x,live Q x->live Q (c x);
 c_id : forall x,live Q x->c (c x)=c x;
 c_eq : forall x y,In (x,y) E -> c x=c y;
 c_op : forall x, internal Q x -> label Q (c x)=label Q x /\
            map c (args Q (c x))=map c (args Q x);
 c_force : forall H m,object ar H->arrow Q H m->respects E H m ->
          forall x,live Q x->bisim H H (cv m x) (cv m (c x))
}.
Definition danger Q c := exists x a,live Q x /\ label Q x=inr a /\ class_cycle (Tgraph Q c) (c x).
Definition stop Q c n := forall x a,live Q x -> label Q x=inr a ->
 forall y,~walk (Tgraph Q c) (c x) n y.
