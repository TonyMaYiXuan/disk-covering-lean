module

public import DiskCovering.N30.Lower.B18.Lenses.Grid.Data
public import DiskCovering.N30.Lower.B18.Lenses.Cells

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensGrid
open Grid.B18Actual.LensGrid (check paid sample turn unit)

open DiskCovering.N30.Lower.B18.Lenses.B18Actual.PairLens Pair.B18Actual.PairLens

def rad (legs : Nat) := legs*218039432
def ceilingRoot (v : Nat) :=
  let h:=Nat.sqrt v
  if h*h=v then h else h+1

def allowance (a d legs : Nat) : Probe :=
  let x:=sample a
  let y:=sample d
  let s:=x.sinLo
  let q:=y.sinLo
  let r:=rad legs
  let cap:=ceilingRoot (r*r-s*s)
  let disk : Int:=(sample (a+d)).sinLo-(r:Int)
  let common : Int:=((q:Int)*(x.cosLo-(cap:Int)))/1000000000
  let lower : Int:=if r<s then 10000000000 else if (r:Int)*y.cosHi≤(s:Int)*1000000000 then max disk common else disk
  ⟨(r:ℚ)/unit,(s:ℚ)/unit,(x.cosLo:ℚ)/unit,(q:ℚ)/unit,(y.cosHi:ℚ)/unit,
   ((sample (a+d)).sinLo:ℚ)/unit,(cap:ℚ)/unit,(lower:ℚ)/unit⟩

def quotation (a d legs : Nat) : Quote := ⟨turn a,turn d,allowance a d legs⟩

private theorem turns (a b : Nat) : turn a+turn b=turn (a+b) := by
  unfold turn
  push_cast
  ring

theorem valid (a d legs : Nat) (ha : a≤500) (hd : d≤500) (ok : checked (allowance a d legs)=true) :
    (quotation a d legs).check=true := by
  have first:=of_decide_eq_true (paid ⟨a,by omega⟩)
  have second:=of_decide_eq_true (paid ⟨d,by omega⟩)
  have together:=of_decide_eq_true (paid ⟨a+d,by omega⟩)
  apply Bool.and_eq_true_iff.mpr
  refine ⟨ok,?_⟩
  apply decide_eq_true
  change 0≤turn a ∧ turn a≤1/4 ∧ 0≤turn d ∧ turn d≤1/4 ∧
    ((sample a).sinLo:ℚ)/unit≤_ ∧ ((sample a).cosLo:ℚ)/unit≤_ ∧
    ((sample d).sinLo:ℚ)/unit≤_ ∧ _≤((sample d).cosHi:ℚ)/unit ∧ ((sample (a+d)).sinLo:ℚ)/unit≤_
  dsimp only [quotation]; rw [turns]
  have bound (i : Nat) (h : i≤500) : 0≤turn i ∧ turn i≤1/4:=by
    unfold turn
    have : (i:ℚ)≤500:=by exact_mod_cast h
    constructor <;> first | positivity | linarith
  exact ⟨(bound a ha).1,(bound a ha).2,(bound d hd).1,(bound d hd).2,
    first.1,first.2.1,second.1,second.2.2,together.1⟩

def offer (a d legs : Nat) : Option Ready :=
  if h : a≤500 ∧ d≤500 ∧ checked (allowance a d legs)=true then
    some ⟨quotation a d legs,valid a d legs h.1 h.2.1 h.2.2⟩
  else none

end DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensGrid
