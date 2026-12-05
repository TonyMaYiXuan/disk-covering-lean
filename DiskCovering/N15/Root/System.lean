module

public import DiskCovering.N15.Root.SystemBase
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace DiskCovering.N15.Root

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- Direct binding of the first 61 polynomial rows to the actual geometric
bars.  In particular the table is not merely an unrelated vanishing system. -/
theorem bar_polynomial (z : Vector) (i : Fin 61) :
    system z ⟨i.val, by have := i.isLt; omega⟩ =
      sqDist (node z (dataEdges.getD i.val (0, 0)).1)
        (node z (dataEdges.getD i.val (0, 0)).2) - z 76 := by
  fin_cases i <;>
    norm_num [system, polynomials, Quadratic.eval, dataEdges, List.getD,
      node, extend, sqDist] <;> ring

/-- Rows 61,…,70 are the ten free anchor unit-circle equations. -/
theorem anchor_polynomial (z : Vector) (i : Fin 10) :
    system z ⟨61 + i.val, by have := i.isLt; omega⟩ =
      sqDist (node z (i.val + 1)) (0, 0) - 1 := by
  fin_cases i <;>
    norm_num [system, polynomials, Quadratic.eval, List.getD,
      node, extend, sqDist] <;> ring

theorem bars_eq (z : Vector) (hz : RootSpec z) (i : Fin 61) :
    sqDist (node z (dataEdges.getD i.val (0, 0)).1)
      (node z (dataEdges.getD i.val (0, 0)).2) = z 76 := by
  have h := congrFun hz.1 ⟨i.val, by have := i.isLt; omega⟩
  rw [bar_polynomial z i] at h
  simpa only [Pi.zero_apply, sub_eq_zero] using h

theorem anchors_unit (z : Vector) (hz : RootSpec z) (i : Fin 11) :
    sqDist (anchor z i) (0, 0) = 1 := by
  by_cases hi : i.val = 0
  · simp [anchor, hi, sqDist]
  · let j : Fin 10 := ⟨i.val - 1, by have := i.isLt; omega⟩
    have h := congrFun hz.1 ⟨61 + j.val, by have := j.isLt; omega⟩
    rw [anchor_polynomial z j] at h
    have hj : j.val + 1 = i.val := by dsimp [j]; omega
    simpa only [Pi.zero_apply, sub_eq_zero, hj, anchor] using h

theorem tightBox_subset_outerBox (z : Vector) (hz : tightBox.Contains z) :
    outerBox.Contains z := by
  intro i
  have h := hz i
  simp only [tightBox, outerBox, box, RootBox.Contains] at *
  constructor <;> linarith [show (1 : ℝ) / 10 ^ 80 ≤ 1 / 10 ^ 60 by norm_num]

/-- Positivity is proved from the actual rational t interval, independently
of existence or a chosen algebraic root. -/
theorem squaredRadius_pos (z : Vector) (hz : tightBox.Contains z) : 0 < z 76 := by
  have h := (hz 76).1
  have hm : (0 : ℝ) < midpoint 76 - 1 / 10 ^ 80 := by
    norm_num [midpoint, centerNumerators, centerDenominator, List.getD]
  exact lt_of_lt_of_le hm h

/-- The supplied strict multiplier margins, read in the same root box. -/
theorem weights_bounds (z : Vector) (hz : tightBox.Contains z) (i : Fin 61) :
    0 < weight z i ∧ weight z i < 1 / 10 := by
  have h := hz ⟨77 + i.val, by have := i.isLt; omega⟩
  have hlo : (0 : ℝ) < midpoint ⟨77 + i.val, by have := i.isLt; omega⟩ - 1 / 10 ^ 80 := by
    fin_cases i <;> norm_num [midpoint, centerNumerators, centerDenominator, List.getD]
  have hhi : midpoint ⟨77 + i.val, by have := i.isLt; omega⟩ + 1 / (10 : ℝ) ^ 80 < 1 / 10 := by
    fin_cases i <;> norm_num [midpoint, centerNumerators, centerDenominator, List.getD]
  exact ⟨lt_of_lt_of_le hlo h.1, lt_of_le_of_lt h.2 hhi⟩

theorem anchorMultipliers_bounds (z : Vector) (hz : tightBox.Contains z) (i : Fin 10) :
    -(1 / 80 : ℝ) < anchorMultiplier z i ∧ anchorMultiplier z i < 0 := by
  have h := hz ⟨138 + i.val, by have := i.isLt; omega⟩
  have hlo : -(1 / 80 : ℝ) <
      midpoint ⟨138 + i.val, by have := i.isLt; omega⟩ - 1 / 10 ^ 80 := by
    fin_cases i <;> norm_num [midpoint, centerNumerators, centerDenominator, List.getD]
  have hhi : midpoint ⟨138 + i.val, by have := i.isLt; omega⟩ + 1 / (10 : ℝ) ^ 80 < 0 := by
    fin_cases i <;> norm_num [midpoint, centerNumerators, centerDenominator, List.getD]
  exact ⟨lt_of_lt_of_le hlo h.1, lt_of_le_of_lt h.2 hhi⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The last (t-stationarity) row of the actual KKT system normalizes the
61 positive rod multipliers. -/
theorem total_weight_polynomial (z : Vector) :
    system z 147 = 1 - ∑ i : Fin 61, weight z i := by
  norm_num [system, polynomials, Quadratic.eval, List.getD, extend,
    weight, Fin.sum_univ_succ]
  ring

theorem weights_sum_one (z : Vector) (hz : RootSpec z) :
    (∑ i : Fin 61, weight z i) = 1 := by
  have h := congrFun hz.1 147
  rw [total_weight_polynomial z] at h
  change 1 - (∑ i : Fin 61, weight z i) = 0 at h
  linarith

end DiskCovering.N15.Root
