module

public import DiskCovering.N22.Lower.Residual.B15

@[expose] public section

/-!
# Marked scalar exclusions used to pass from the census to D1--D4

All F/G/J/M support-line hypotheses have been discharged.  The remaining
inputs refer to the actual owner-arc partition and marked winding capacity.
-/

namespace DiskCovering.N22.Lower.Residual.MarkedCounts

open scoped BigOperators
open CapacityKind

noncomputable section

def thirteenKinds : Fin 7 → CapacityKind :=
  ![single, single, single, single, single, single, markedDouble]

def thirteenIntercept : CapacityKind → ℝ
  | single => 444319 / 1000000
  | markedDouble => 2912159 / 10000000
  | _ => 0

def fourteenKinds : Fin 8 → CapacityKind :=
  ![single, single, single, single, single, single, markedSingle, markedSingle]

def fourteenIntercept : CapacityKind → ℝ
  | single => 2690821 / 10000000
  | markedSingle => 741597 / 5000000
  | _ => 0

theorem thirteen_budget :
    (∑ i, thirteenIntercept (thirteenKinds i)) -
      (4 : ℝ) * (1 - 6 * arcCap) = 228282499 / 250000000 := by
  norm_num [thirteenKinds, thirteenIntercept, Fin.sum_univ_succ, arcCap]

theorem fourteen_seven_budget :
    (∑ i, DiskCovering.N22.Lower.Residual.B15.sevenIntercept (DiskCovering.N22.Lower.Residual.B15.sevenKinds i)) -
      (9 / 10 : ℝ) * (1 - 7 * arcCap) = 2231947563 / 2500000000 := by
  norm_num [DiskCovering.N22.Lower.Residual.B15.sevenKinds, DiskCovering.N22.Lower.Residual.B15.sevenIntercept, Fin.sum_univ_succ, arcCap]

theorem fourteen_eight_budget :
    (∑ i, fourteenIntercept (fourteenKinds i)) -
      (9 / 5 : ℝ) * (1 - 6 * arcCap) = 77447769 / 78125000 := by
  norm_num [fourteenKinds, fourteenIntercept, Fin.sum_univ_succ, arcCap]

/-- B13, k8, K7: an origin-covering cycle vertex whose incident edges share
the unique repeated owner would force the impossible six-F/one-M budget. -/
theorem thirteen_eight_seven_excluded (a : ArcPartition 13 7)
    (hdomain : ∀ i, capacityDomain (thirteenKinds i) (a.usedArc i))
    (hcycle : 1 ≤ ∑ i, capacity (thirteenKinds i) (a.usedArc i)) : False := by
  refine exclude_priced a thirteenKinds 4 thirteenIntercept
    (by norm_num) hdomain ?_ hcycle ?_
  · intro i
    fin_cases i <;> simp [thirteenKinds, thirteenIntercept] <;>
      first | exact DiskCovering.N22.Lower.Residual.ScalarLines.mark13_F | exact DiskCovering.N22.Lower.Residual.MarkedLines.mark13_M
  · norm_num [thirteenKinds, thirteenIntercept, Fin.sum_univ_succ, arcCap]

/-- B14, k7, K7: the origin-covering vertex must be outside the cycle. -/
theorem fourteen_seven_seven_excluded (a : ArcPartition 14 7)
    (hdomain : ∀ i, capacityDomain (DiskCovering.N22.Lower.Residual.B15.sevenKinds i) (a.usedArc i))
    (hcycle : 1 ≤ ∑ i, capacity (DiskCovering.N22.Lower.Residual.B15.sevenKinds i) (a.usedArc i)) : False := by
  refine exclude_priced a DiskCovering.N22.Lower.Residual.B15.sevenKinds (9 / 10) DiskCovering.N22.Lower.Residual.B15.sevenIntercept
    (by norm_num) hdomain ?_ hcycle ?_
  · intro i
    fin_cases i <;> simp [DiskCovering.N22.Lower.Residual.B15.sevenKinds, DiskCovering.N22.Lower.Residual.B15.sevenIntercept] <;>
      first | exact DiskCovering.N22.Lower.Residual.ScalarLines.mark7_F | exact DiskCovering.N22.Lower.Residual.MarkedLines.mark7_J
  · norm_num [DiskCovering.N22.Lower.Residual.B15.sevenKinds, DiskCovering.N22.Lower.Residual.B15.sevenIntercept, Fin.sum_univ_succ, arcCap]

/-- B14, k8: eight distinct owners would give the impossible six-F/two-J
budget, so an actual marked eight-cycle has K ≤ 7. -/
theorem fourteen_eight_eight_excluded (a : ArcPartition 14 8)
    (hdomain : ∀ i, capacityDomain (fourteenKinds i) (a.usedArc i))
    (hcycle : 1 ≤ ∑ i, capacity (fourteenKinds i) (a.usedArc i)) : False := by
  refine exclude_priced a fourteenKinds (9 / 5) fourteenIntercept
    (by norm_num) hdomain ?_ hcycle ?_
  · intro i
    fin_cases i <;> simp [fourteenKinds, fourteenIntercept] <;>
      first | exact DiskCovering.N22.Lower.Residual.ScalarLines.mark14_F | exact DiskCovering.N22.Lower.Residual.MarkedLines.mark14_J
  · norm_num [fourteenKinds, fourteenIntercept, Fin.sum_univ_succ, arcCap]

end

end DiskCovering.N22.Lower.Residual.MarkedCounts
