module

public import DiskCovering.N24.Lower.Exact.SortedArraySearch
public import DiskCovering.N24.Lower.B15.Circle.RaisedData
public import DiskCovering.N24.Lower.B15.Circle.CountEnvelope
public import Init.Data.Array.BinSearch
meta import DiskCovering.N24.Lower.B15.Circle.RaisedData
meta import DiskCovering.N24.Lower.B15.Circle.CountEnvelope
meta import DiskCovering.N24.Lower.Exact.SortedArraySearch

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle.RaisedEnvelope
open Exact.Root.BoundedCompositions
open scoped BigOperators

abbrev PortIndex := Fin 8
abbrev TrialIndex := Fin 16
abbrev Counts := PortIndex → ℕ

def coefficientTable := DiskCovering.N24.Lower.B15.Circle.RaisedData.coefficients.decode.getD #[]
def depthTable := DiskCovering.N24.Lower.B15.Circle.RaisedData.depths.decode.getD #[]
attribute [irreducible] coefficientTable depthTable

def depth (m : TrialIndex) : ℕ :=
  if m.val < 8 then 0 else (depthTable.getD (m.val-8) 0).toNat

def lower (m : TrialIndex) (d : ℕ) (counts : Counts) : ℤ :=
  if m.val < 8 then 1 else
    let key := ((m.val-8)*32+d)*32^8+∑ p : PortIndex, counts p*32^p.val
    match DiskCovering.N24.Lower.Exact.SortedArraySearch.search coefficientTable (Int.ofNat (key*200000))
        (fun a b => decide (a.toNat/200000 < b.toNat/200000)) with
    | some x => x%200000-100000
    | none => 1

abbrev counts {d : ℕ} (v : Fin d → PortIndex) := DiskCovering.N24.Lower.B15.Circle.CountEnvelope.counts v
abbrev stepCheck (m : TrialIndex) := DiskCovering.N24.Lower.B15.Circle.CountEnvelope.stepCheck (lower m)

private theorem checks : ∀ m : TrialIndex, depth m ≤ 14 ∧
    (∀ k : Fin 14, k.val < depth m →
      checkAllWords (6+k.val) 8 (6+k.val) (stepCheck m (5+k.val)) = true) ∧
    checkAllWords (5+depth m) 8 (5+depth m)
      (fun w => decide (1 ≤ lower m (5+depth m) w)) = true := by native_decide

theorem positive (m : TrialIndex) (x : PortIndex → ℝ) (hx : ∀ p,0≤x p) (h1 : ∑ p,x p=1) :
    1≤Radial.DirectPrice.expect x (fun v : Fin 5 → PortIndex=> (lower m 5 (counts v):ℝ)) :=
  DiskCovering.N24.Lower.B15.Circle.CountEnvelope.positive (lower m) (depth m)
    (fun k hk=>(checks m).2.1 ⟨k,by have := (checks m).1; omega⟩ hk)
    (checks m).2.2 x hx h1

end DiskCovering.N24.Lower.B15.Circle.RaisedEnvelope
