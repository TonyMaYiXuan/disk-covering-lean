module

public import DiskCovering.N17.Lower.Classification.DirectCertificate
public import DiskCovering.Geometry.Basic.AngleIncrement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-! The continuous F/G/Q statements consumed by the actual geometry. -/

namespace DiskCovering.N17.Lower.Classification.ActualPrice

open DiskCovering.N17.Lower.Classification.DirectCertificate

def U : ℚ := 14927 / 50000

def domainEnd : PriceKind → ℚ
  | .f | .g => 193 / 2000
  | .q => 2037 / 10000

def weightedNormSq (w c : ℝ) : ℝ := w^2 + (1 - w)^2 + 2 * w * (1 - w) * c

noncomputable def radialValue (kind : PriceKind) (r : ℝ) : ℝ :=
  match kind with
  | .g => Real.arcsin (2 * (U : ℝ) / r) / Real.pi
  | .f | .q => Real.arcsin ((U : ℝ) / (r - (U : ℝ))) / Real.pi

/-- Exact continuous hypotheses on the same actual owner radius. For Q,
every convex weighting follows from its near/far anchor pair. -/
noncomputable def RadialConditions (kind : PriceKind) (a r : ℝ) : Prop :=
  match kind with
  | .f | .g => 1 + r^2 - 2 * Real.cos (Real.pi * a) * r ≤ (U : ℝ)^2
  | .q => ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      1 + r^2 - 2 * Real.sqrt (weightedNormSq w (Real.cos (2 * Real.pi * a))) * r ≤
        (9 - 8 * w) * (U : ℝ)^2

open scoped RealInnerProductSpace
open InnerProductGeometry

/-- Two genuine unit anchors and near/far rods imply the scalar quadratic
used by the Q price, with arbitrary nonnegative convex weighting. -/
theorem weighted_anchor_quadratic
    (q₀ q₁ b : ℂ) (r w C : ℝ)
    (hr : 0 ≤ r) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hq₀ : ‖q₀‖ = 1) (hq₁ : ‖q₁‖ = 1)
    (hrod₀ : ‖q₀ - b‖ ≤ r) (hrod₁ : ‖q₁ - b‖ ≤ 3 * r)
    (hsum : ‖w • q₀ + (1 - w) • q₁‖ ≤ C) :
    1 + ‖b‖^2 - 2 * C * ‖b‖ ≤ (9 - 8 * w) * r^2 := by
  have hs₀ : ‖q₀ - b‖^2 ≤ r^2 := by nlinarith [norm_nonneg (q₀ - b)]
  have hs₁ : ‖q₁ - b‖^2 ≤ (3 * r)^2 := by nlinarith [norm_nonneg (q₁ - b)]
  have he₀ := congrArg (fun t : ℝ => w * t) (norm_sub_sq_real q₀ b)
  have he₁ := congrArg (fun t : ℝ => (1 - w) * t) (norm_sub_sq_real q₁ b)
  rw [hq₀] at he₀
  rw [hq₁] at he₁
  have hw₀ := mul_le_mul_of_nonneg_left hs₀ hw0
  have hw₁ := mul_le_mul_of_nonneg_left hs₁ (by linarith : 0 ≤ 1 - w)
  have hc := real_inner_le_norm (w • q₀ + (1 - w) • q₁) b
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at hc
  have hm := mul_le_mul_of_nonneg_right hsum (norm_nonneg b)
  nlinarith

end DiskCovering.N17.Lower.Classification.ActualPrice
