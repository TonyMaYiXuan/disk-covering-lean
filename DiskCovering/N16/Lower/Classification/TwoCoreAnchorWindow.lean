module

public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Classification.CommonAnchor
public import DiskCovering.N16.Lower.Classification.BoundaryRodCap

@[expose] public section

namespace DiskCovering.N16.Lower.Classification
open Root (exactRoot)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model InnerProductGeometry

noncomputable section

/-- The certified three-rod window used in the weighted outside-ear bound. -/
theorem twoCore_sharp_anchor_window (ρ : ℝ) (s : TwoCoreInput ρ)
    (v : Fin 16) (θ : ℝ) (hv : s.centers v ≠ (0, 0))
    (hnear : ‖pointComplex (s.centers v) - pointComplex (circlePoint θ)‖ ≤ 3*ρ) :
    |Complex.arg (pointComplex (s.centers v) / pointComplex (circlePoint θ))| <
      Real.pi*(37566/100000) := by
  let p := pointComplex (s.centers v)
  let q := pointComplex (circlePoint θ)
  let δ := Real.pi*(37566/100000)
  have hq : ‖q‖ = 1 := pointComplex_circle_norm θ
  have hp0 : p ≠ 0 := pointComplex_ne_zero hv
  have hq0 : q ≠ 0 := norm_ne_zero_iff.mp (by rw [hq]; norm_num)
  have hρ := twoCore_radius_le_sharp ρ s
  have hρ' : ρ < (Input.forceUpper : ℝ) := by
    simpa [Input.forceUpper] using s.radius_lt.trans exactRoot.radius_lt_force_upper
  have hs : 3*ρ < Real.sin δ := by
    have hm := sixRod_sine_margin
    dsimp [δ]
    linarith
  have hmargin : (3*ρ)^2 < ‖q‖^2*(Real.sin δ)^2 := by
    rw [hq]
    nlinarith [s.radius_nonneg, mul_pos (sub_pos.mpr hs)
      (show 0 < Real.sin δ + 3*ρ by linarith [s.radius_nonneg])]
  have hang := angle_lt_of_close_sine p q (3*ρ) δ
    (by linarith [s.radius_nonneg]) (by rw [hq]; linarith) hnear
    (by dsimp [δ]; positivity) (by dsimp [δ]; linarith [Real.pi_pos]) hmargin
  rw [Complex.angle_eq_abs_arg hp0 hq0] at hang
  exact hang

end
end DiskCovering.N16.Lower.Classification
