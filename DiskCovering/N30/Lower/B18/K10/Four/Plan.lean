module

public import DiskCovering.N30.Lower.B18.K10.Four.Tariffs
public import DiskCovering.N30.Lower.B18.K10.Grade
public import DiskCovering.N30.Lower.B18.K10.Pairs.Exit
meta import DiskCovering.N30.Lower.B18.K10.Four.Tariffs
meta import DiskCovering.N30.Lower.B18.K10.Grade
meta import DiskCovering.N30.Lower.B18.K10.Pairs.Exit

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Four.B18Actual.TenFourPlan
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry
open scoped BigOperators

def low : Site:=.inr (.inr false)
def high : Site:=.inr (.inr true)
def shellOnly (v : Site) : Bool:=match v with | .inr (.inl _)=>true | _=>false
def owner (v : Site) : Bool:=!inside v
def corner (v : Site) : Int:=if owner v then -50000 else 0
def direct (F : Finset Tile) (t : Tile) (x : Site) (test : Site→Bool) :=
  (F.erase t).checkAny (fun u=>u.checkAny (fun y=>decide (u.erase y=t.erase x) && test y))
def pay (F : Finset Tile) (t : Tile) (x : Site) : Int:=
  if low∈t then if x=low then -25001 else 0
  else if high∈t then
    if x=high then
      let port:=(t.erase x).checkAny (fun v=>decide (({low,high,v}:Tile)∈F))
      if direct F t x owner then (if port then -2500 else -6600) else (if port then 4200 else 0)
    else 0
  else if t.checkAll shellOnly && !(t.checkAny fun v=>direct F t v deep) then
    let candidates:=(List.finRange 10).filter (fun i=>decide (shell i∈t) && direct F t (shell i) owner)
    if candidates.head?.map shell=some x then -6600 else 0
  else 0

def posted (give : Tile→Site→Int) (t : Tile) (x : Site) (u : Tile) (y : Site) : Int:=
  if t≠u ∧ t.erase x=u.erase y then give t x-give u y else 0
def edgeTotal (F : Finset Tile) (give : Tile→Site→Int) (t : Tile) (x : Site) : Int:=∑u∈F,∑y∈u,posted give t x u y
def correction (F : Finset Tile) := edgeTotal F (pay F)
def initial (v : Site) : Int:=if v=low then 25001 else 0
def areaWeight (t : Tile) : Int:=if low∈t then 0 else 100000
def recipe (F : Finset Tile) (t : Tile) : DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.Weights:=
  ⟨areaWeight t,fun i=>corner (DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.order t i),fun i=>
    let x:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.order t i
    initial x+correction F t x⟩
def ceiling (F : Finset Tile) := ∑t∈F,DiskCovering.N30.Lower.B18.K10.Four.B18Actual.TenFourTariffs.price (recipe F t)
def floor : ℚ:=8.09*(2*3.141592)-18*1.5968
def paid (C : Finset Tile) :=
  let F:=Pairs.B18Actual.TenPairPlan.whole C
  decide (F.card=22) && F.checkAll DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.shaped && decide (ceiling F<floor)

theorem reverse (give : Tile→Site→Int) (t : Tile) (x : Site) (u : Tile) (y : Site) :
    posted give t x u y= -posted give u y t x:=by
  by_cases h:t=u
  · subst u;simp [posted]
  by_cases side:t.erase x=u.erase y
  · simp [posted,h,Ne.symm h,side]
  · simp [posted,h,Ne.symm h,side,Ne.symm side]

set_option maxRecDepth 200000 in
theorem complete : ∀b:Fin 8,2≤b.val →
    (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices 1 b.val).checkAll (fun c=>paid (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c))=true:=by
  native_decide

end DiskCovering.N30.Lower.B18.K10.Four.B18Actual.TenFourPlan
