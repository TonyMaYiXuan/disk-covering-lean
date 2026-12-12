module

public import DiskCovering.N13.Root.AnchorMatrix
meta import DiskCovering.N13.Root.AnchorMatrix
meta import DiskCovering.N13.Root.AnchorData
meta import DiskCovering.N13.Root.Checker
meta import DiskCovering.N13.Root.Input
meta import DiskCovering.N13.Root.Polynomial
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Energy.Graph.IntervalMatrixPositive
meta import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.Exact.Interval.Interval

@[expose] public section

namespace DiskCovering.N13.Root.AnchorMatrix

open Energy.Graph.IntervalMatrixPositive

theorem triangular : triangularCheck transform = true := by native_decide

theorem dominant : dominanceCheckArray transform entryBox = true := by native_decide

theorem positive (d : Coordinate → ℝ) (hd : d ≠ 0) : 0 < Energy.Graph.GramDomination.quad entry d :=
  congruence_positive transform entryBox triangular
    ((dominanceCheckArray_eq transform entryBox) ▸ dominant) entry entry_mem d hd

/-- The final scalar step of the anchor isolation argument. Here a is the
squared Frobenius norm of the anchor displacement. -/
theorem zero_of_local_energy (d : Coordinate → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hdistance : a ≤ 1/64)
    (henergy : Energy.Graph.GramDomination.quad entry d ≤ 296*(49/2500 : ℝ)^2*a^2 - (19/10000)*a) :
    d = 0 := by
  by_contra hd
  have hp := positive d hd
  have hs := mul_nonneg ha (sub_nonneg.mpr hdistance)
  nlinarith only [hp, henergy, ha, hs]

end DiskCovering.N13.Root.AnchorMatrix
