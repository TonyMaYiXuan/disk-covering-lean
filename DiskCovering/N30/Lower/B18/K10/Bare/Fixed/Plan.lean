module

public import DiskCovering.N30.Lower.B18.K10.Bare.Deep.Price
public import DiskCovering.N30.Lower.B18.K10.Bare.Fixed.Fares
meta import DiskCovering.N30.Lower.B18.K10.Bare.Deep.Price
meta import DiskCovering.N30.Lower.B18.K10.Bare.Fixed.Fares

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.Fixed.B18Actual.TenBareFixedPlan
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Four.B18Actual.TenFourPlan Deep.B18Actual.TenBareDeepData Stars.B18Actual.TenStarGeometry
open scoped BigOperators Fin.NatCast

def base (a : Nat) (s : Fin 10) := DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center (DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.bare s a)
def frame (s : Fin 10) (p : Nat) (back : Bool) := if back then s+(p:Fin 10) else s

def give (r : Row) (s : Fin 10) (back : Bool) (F : Finset Tile) (t : Tile) (x : Site) : Int:=
  let p:=Deep.B18Actual.TenBareDeepPrice.field r s back
  let e:=t.erase x
  ∑u∈F.erase t,∑y∈u,if u.erase y=e ∧ p.grade x<p.grade y then p.quote e (p.grade x) (p.grade y) else 0

def fee (r : Row) (s : Fin 10) : Site→Int
  | .inl _=> -45000
  | .inr (.inl v)=>if v=s then r.port else 0
  | .inr (.inr false)=>r.first
  | .inr (.inr true)=>r.second

def portEdge (s : Fin 10) (e : Tile) := decide (∃b : Fin 18,e={shell s,.inl b})
def surcharge (r : Row) (s : Fin 10) (e : Tile) : Int :=
  (if e=Ears.B18Actual.TenEarDeep.diagonal then r.diagonal else 0)+(if portEdge s e then r.rebate else 0)
def recipe (r : Row) (s : Fin 10) (back : Bool) (F : Finset Tile) (t : Tile) : DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.Weights :=
  let v:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.order t
  ⟨100000,fun i=>fee r s (v i),fun i=>edgeTotal F (give r s back F) t (v i)+surcharge r s (t.erase (v i))⟩
def portIncidence (s : Fin 10) (t : Tile) := (t.filter fun x=>portEdge s (t.erase x)).card
def total (r : Row) (s : Fin 10) (back : Bool) (F : Finset Tile) :=
  ∑t∈F,DiskCovering.N30.Lower.B18.K10.Bare.Fixed.B18Actual.TenBareFixedFares.price (recipe r s back F t)
def check (j : Fin 8) (start : Fin 10) (back : Bool) :=
  let r:=rows j
  let s:=frame start r.span back
  let F:=Pairs.B18Actual.TenPairPlan.whole (base r.span start)
  decide (F.card=22 ∧ (∑t∈F,Ears.B18Actual.TenEarDeep.incidence t)=2 ∧ (∑t∈F,portIncidence s t)=2 ∧
    0≤r.rebate ∧ r.diagonal≤0 ∧
    total r s back F-Ears.B18Actual.TenEarCenter.credit (Ears.B18Actual.TenEarCenter.fee (Deep.B18Actual.TenBareDeepPrice.tariff r) (Deep.B18Actual.TenBareDeepPrice.ports r s))≤r.cap) &&
      F.checkAll DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.shaped

set_option maxRecDepth 200000 in
theorem checked (j : Fin 8) (s : Fin 10) (back : Bool) : check j s back=true:=by
  revert j s back; native_decide

end DiskCovering.N30.Lower.B18.K10.Bare.Fixed.B18Actual.TenBareFixedPlan
