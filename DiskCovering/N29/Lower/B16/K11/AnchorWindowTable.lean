module

public import DiskCovering.N29.Lower.B16.K11.AnchorWindowKernel
public import DiskCovering.N29.Lower.Exact.CirclePhaseSupport
meta import DiskCovering.N29.Lower.B16.K11.AnchorWindowKernel
meta import DiskCovering.N29.Lower.Exact.CirclePhaseSupport

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
open Geometry.Basic (length)

def phaseAt (k : Nat) : DiskCovering.N29.Lower.Exact.CirclePhaseSupport.Phase :=
  let (a, b, c, s, ex, ey, w) := windows.getD k (0, 0, 0, 0, 0, 0, 0)
  ⟨(a : ℚ) / 10^9, (b : ℚ) / 10^9, (c : ℚ) / 10^12, (s : ℚ) / 10^12,
    (ex : ℚ) / 10^32, (ey : ℚ) / 10^32, (w : ℚ) / 10^32⟩

def findPhase (a b : ℚ) : Nat → Nat → Nat → Nat
  | 0, l, _ => l
  | k + 1, l, h =>
    if l ≥ h then l else
      let m := (l + h) / 2
      let p := phaseAt m
      if p.lo < a ∨ (p.lo = a ∧ p.hi < b) then findPhase a b k (m + 1) h
      else findPhase a b k l m

def index (m : T) (i j : Fin 16) := findPhase (lower m i j) (upper m i j) 16 0 windows.size

def phase (m : T) (i j : Fin 16) := phaseAt (index m i j)

def addressOK (m : T) (i j : Fin 16) :=
  let k := index m i j
  let p := phaseAt k
  decide (k < windows.size ∧ p.lo ≤ lower m i j ∧ upper m i j ≤ p.hi)

def tableOK (m : T) (i j : Fin 16) :=
  addressOK m i j && DiskCovering.N29.Lower.Exact.CirclePhaseSupport.supported (phase m i j)

def audit (m : T) := pairs.all (fun z => tableOK m z.1 z.2)

def matrixAt (w : S → Nat) := pass (short w) rounds

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
theorem first : pairs.length = 120 ∧
    (pairs.map (fun z => index (matrixAt (g firstId)) z.1 z.2)).toArray = firstEntries ∧
    audit (matrixAt (g firstId)) = true := by native_decide

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
