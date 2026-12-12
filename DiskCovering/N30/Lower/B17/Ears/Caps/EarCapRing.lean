module

public import DiskCovering.N30.Lower.B17.Ears.Caps.EarCapLedger
meta import DiskCovering.N30.Lower.B17.Ears.Caps.EarCapLedger

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Ears.Caps.EarCapRing
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.N30.Lower.B17.Ears.Caps.EarCapTariff
open scoped BigOperators Fin.NatCast

abbrev Ix:=Fin 17
structure Roof where
  kind:Nat
  left:Int
  right:Int
  cents:Nat
deriving BEq,DecidableEq,Repr
structure Page where
  m:Nat
  ears:Bool
  apart:Nat
  width:Nat
  turn:Nat
  ear:Int
  cap:Int
  cross:Int
  roofs:List Roof
deriving DecidableEq
def Roof.tariff (r:Roof) (p:Page):Rate:=
  ⟨if r.kind=2 then p.m-1 else r.kind,decide (r.kind=2),(p.turn:ℚ)/100,
    (r.left:ℚ)/100,(r.right:ℚ)/100,(r.cents:ℚ)/10000⟩
def Page.certified (p:Page):Bool:=p.roofs.all fun b=>check (b.tariff p) 47 (region (b.tariff p))
structure Layout where
  m:Fin 9
  mark:Option Ix
  hat:Fin 4
deriving DecidableEq

def kept (g:Layout):Prop:=
  match g.mark with
  | none=>(g.hat.val=3 ∧ g.m.val=2) ∨ (g.hat.val=2 ∧ g.m.val=6)
  | some e=>g.hat.val=3 ∧ 2≤g.m.val ∧ g.m.val≤5 ∧ g.m.val≤e.val ∧ e.val≤15
instance (g:Layout):Decidable (kept g):=by cases g with | mk m e h=> cases e <;> unfold kept <;> infer_instance

def longCase (g:Layout):Prop:=
  match g.mark with
  | none=>False
  | some e=>(g.hat.val=3 ∧ 6≤g.m.val ∨ g.hat.val=2 ∧ 7≤g.m.val) ∧ g.m.val≤e.val ∧ e.val≤15
instance (g:Layout):Decidable (longCase g):=by cases g with | mk m e h=>cases e <;> unfold longCase <;> infer_instance
def legal (g:Layout):Prop:=kept g ∨ longCase g
instance (g:Layout):Decidable (legal g):=by unfold legal;infer_instance

def keep (g:Layout) (i:Ix):Bool:=decide (i=0) ||
  (decide (g.m.val ≤ i.val) && !(g.mark.any fun e=>decide (i=e+1)))
def kind (g:Layout) (i:Ix):Nat:=if i=0 then 2 else if g.mark=some i then 1 else 0
def advance (g:Layout) (i:Ix):Nat:=if i=0 then g.m.val else if g.mark=some i then 2 else 1
def after (g:Layout) (i:Ix):Ix:=i+(advance g i:Ix)
def before (g:Layout) (i:Ix):Ix:=((List.finRange 17).find? (fun j=>keep g j && decide (after g j=i))).getD 0
def distance (g:Layout):Nat:=match g.mark with
  | none=>0
  | some e=>min 2 (min (e.val-g.m.val) (15-e.val))
def fits (g:Layout) (p:Page):Bool:=decide (g.m.val≤p.m) && decide (g.hat.val≤p.width) && p.ears==g.mark.isSome && p.apart==distance g
def exchange (p:Page) (a b:Nat):Int:=
  if a=0 then -(if b=1 then p.ear else if b=2 then p.cap else 0)
  else if b=0 then (if a=1 then p.ear else p.cap)
  else if a=2 then p.cross else -p.cross
def firstFee (g:Layout) (p:Page) (i:Ix):Int:=exchange p (kind g i) (kind g (before g i))
def lastFee (g:Layout) (p:Page) (i:Ix):Int:=exchange p (kind g i) (kind g (after g i))
def backwards (g:Layout) (p:Page) (i:Ix):Bool:=decide (lastFee g p i<firstFee g p i)
def get (g:Layout) (p:Page) (i:Ix):Option Roof:=
  let a:=firstFee g p i;let b:=lastFee g p i
  p.roofs.find? fun r=>r.kind==kind g i && r.left==min a b && r.right==max a b
def ceiling (g:Layout) (p:Page) (i:Ix):ℚ:=if keep g i then ((((get g p i).map Roof.cents).getD 0:Nat):ℚ)/10000 else 0
def incidence (g:Layout) (p:Page) (i j:Ix):Int:=
  if keep g i then (if i=j then firstFee g p i else 0)+(if after g i=j then lastFee g p i else 0) else 0
def valid (g:Layout) (p:Page):Prop:=
  fits g p=true ∧ 0<p.turn ∧ (∀i,keep g i=true → ∃r∈p.roofs,get g p i=some r ∧
    r.kind=kind g i ∧ (DiskCovering.N30.Lower.B17.Ears.Caps.EarCapTariff.atStart (r.tariff p) (backwards g p i):ℚ)=(firstFee g p i:ℚ)/100 ∧
    (DiskCovering.N30.Lower.B17.Ears.Caps.EarCapTariff.atEnd (r.tariff p) (backwards g p i):ℚ)=(lastFee g p i:ℚ)/100 ∧
    ceiling g p i=(r.tariff p).ceiling) ∧
  (∀j:Ix,(∑i:Ix,incidence g p i j)=0) ∧
  (∑i:Ix,ceiling g p i)+(22-2*(g.hat.val:ℚ))*(12990381057/10^10)<2*(3141592/10^6)*((p.turn:ℚ)/100)
instance (g:Layout) (p:Page):Decidable (valid g p):=by unfold valid;infer_instance
end DiskCovering.N30.Lower.B17.Ears.Caps.EarCapRing
