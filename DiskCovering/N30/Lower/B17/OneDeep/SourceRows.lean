module

public import DiskCovering.N30.Lower.B17.OneDeep.Source

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OneDeep
open DiskCovering.N30.Lower.Classification Classification.TenDisk Classification.OneDeep

structure Rule where
  span : Span
  height : ℕ
  step : ℕ
  first : ℤ
  second : ℤ
  cost : ℕ

def Rule.tree (r : Rule) :=
  build r.span (fun i=>ringProbe Classification.OneDeep.Directions.points ⟨9996,true,1000,r.first,r.second⟩ (r.step*i)) r.height 0

def Rule.passes (r : Rule) (d : ℕ) :=
  let s:=r.tree
  s.rows.all sourcePoint && check [s] 15820 r.cost 34 Classification.OneDeep.world &&
    decide (d*r.cost<mass s.rows)

def Rule.price (r : Rule) {d : ℕ} (h : r.passes d=true) : SourcePrice d where
  span:=r.span
  tree:=r.tree
  sound:=build_sound _ _ _ _
  cost:=r.cost
  tested:=(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  priced:=(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  strict:=of_decide_eq_true (Bool.and_eq_true_iff.mp h).2

end DiskCovering.N30.Lower.B17.OneDeep
