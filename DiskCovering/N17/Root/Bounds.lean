module

public import DiskCovering.N17.Root.Radius
public import Mathlib.Tactic

@[expose] public section

/-! Consequences of the *actual* 81-coordinate root box.  The existence
argument belongs to `Isolation`; none of the lemmas in this file change the
root specification or introduce an independent numerical radius. -/

namespace DiskCovering.N17.Root

noncomputable section

def center (i : Fin 81) : ℝ :=
  (centerNumerator i : ℝ) / centerDenominator

def boxRadius : ℝ := (boxNumerator : ℝ) / boxDenominator

theorem boxRadius_pos : 0 < boxRadius := by
  norm_num [boxRadius, boxNumerator, boxDenominator]

theorem coordinate_bounds {z : Fin 81 → ℝ} (hz : RootSpec z) (i : Fin 81) :
    center i - boxRadius ≤ z i ∧ z i ≤ center i + boxRadius := by
  have h := abs_le.mp (hz.1 i)
  change -boxRadius ≤ z i - center i ∧ z i - center i ≤ boxRadius at h
  constructor <;> linarith [h.1, h.2]

theorem squaredRadius_pos {z : Fin 81 → ℝ} (hz : RootSpec z) :
    0 < z 42 := by
  have h := (coordinate_bounds hz 42).1
  have hc : 0 < center 42 - boxRadius := by
    norm_num [center, centerNumerator, centerDenominator,
      boxRadius, boxNumerator, boxDenominator]
  exact lt_of_lt_of_le hc h

theorem squaredRadius_lt_upper {z : Fin 81 → ℝ} (hz : RootSpec z) :
    z 42 < ((14927 : ℝ) / 50000)^2 := by
  have h := (coordinate_bounds hz 42).2
  have hc : center 42 + boxRadius < ((14927 : ℝ) / 50000)^2 := by
    norm_num [center, centerNumerator, centerDenominator,
      boxRadius, boxNumerator, boxDenominator]
  exact lt_of_le_of_lt h hc

theorem radius_nonneg : 0 ≤ radius := Real.sqrt_nonneg _

theorem radius_sq (h : RootIdentityGoal) : radius^2 = exactRoot 42 := by
  exact Real.sq_sqrt (squaredRadius_pos (exactRoot_spec h.exists)).le

theorem radius_pos (h : RootIdentityGoal) : 0 < radius := by
  exact Real.sqrt_pos.2 (squaredRadius_pos (exactRoot_spec h.exists))

/-- This bound also holds on the definition's empty-root branch, where the
chosen vector is zero.  It is not a substitute for root existence. -/
theorem radius_lt_upper : radius < (14927 : ℝ) / 50000 := by
  classical
  by_cases hex : ∃ z, RootSpec z
  · have hs := exactRoot_spec hex
    have ht := squaredRadius_pos hs
    have hb := squaredRadius_lt_upper hs
    have hsq : radius^2 = exactRoot 42 := Real.sq_sqrt ht.le
    have hn := radius_nonneg
    nlinarith
  · norm_num [radius, exactRoot, hex]

theorem radius_lt_half : radius < (1 : ℝ) / 2 := by
  linarith [radius_lt_upper]

theorem root_unique (h : RootIdentityGoal) {z : Fin 81 → ℝ}
    (hz : RootSpec z) : z = exactRoot :=
  h.unique hz (exactRoot_spec h.exists)

end

end DiskCovering.N17.Root
