module

public import DiskCovering.Energy.Analytic.AnchoredTaylor

@[expose] public section

/-!
# Small-angle sine/cosine ratio bounds

The rational certificate `X ≤ T * (1-X²/2)` bounds the tangent ratio on an
entire real interval.  The proof uses the existing one-sided Taylor estimates,
not trigonometric samples or an unproved numerical tangent evaluation.
-/

namespace DiskCovering.N24.Lower.Energy.CircleTangentBounds

noncomputable section

/-- A division-safe tangent bound on the whole interval `0 ≤ x ≤ X ≤ 1/4`.
The linear lower bound retains the exact first-order dependence on `x`. -/
theorem small_angle_bounds {x X T : ℝ}
    (hx : 0 ≤ x) (hxX : x ≤ X) (hX : X ≤ 1/4)
    (hT : 0 < T) (hcert : X ≤ T*(1-X^2/2)) :
    0 < Real.cos x ∧ 0 ≤ Real.sin x / Real.cos x ∧
      x ≤ Real.sin x / Real.cos x ∧ Real.sin x / Real.cos x ≤ T := by
  have hX0 : 0 ≤ X := hx.trans hxX
  have hxQuarter : x ≤ (1/4 : ℝ) := hxX.trans hX
  have hxSq : x^2 ≤ (1/4 : ℝ)^2 :=
    (sq_le_sq₀ hx (by norm_num : (0 : ℝ) ≤ 1/4)).2 hxQuarter
  have hxSqX : x^2 ≤ X^2 := (sq_le_sq₀ hx hX0).2 hxX
  have hcos := DiskCovering.Energy.Analytic.AnchoredTaylor.cosine_remainder_bounds (T := x) (t := x)
    (by simpa only [abs_of_nonneg hx] using (le_rfl : x ≤ x))
  have hcosLower : 1-x^2/2 ≤ Real.cos x := by linarith [hcos.2]
  have hcosUpper : Real.cos x ≤ 1-x^2/2+x^4/24 := by nlinarith [hcos.1]
  have hcosPos : 0 < Real.cos x := by nlinarith [hcosLower, hxSq]
  have hsinError := DiskCovering.Energy.Analytic.AnchoredTaylor.sine_linear_error x
  rw [abs_of_nonneg hx] at hsinError
  have hsinLower : x-x^3/6 ≤ Real.sin x := by
    have h := (abs_le.mp hsinError).1
    linarith
  have hsinAbs := Real.abs_sin_sub_sin_le x 0
  simp only [Real.sin_zero, sub_zero, abs_of_nonneg hx] at hsinAbs
  have hsinUpper : Real.sin x ≤ x := (abs_le.mp hsinAbs).2
  have hsinNonneg : 0 ≤ Real.sin x := by
    have hfactor : 0 ≤ 1-x^2/6 := by nlinarith [hxSq]
    have hproduct := mul_nonneg hx hfactor
    nlinarith [hsinLower]
  have hlinear : x * Real.cos x ≤ Real.sin x := by
    have hscaled := mul_le_mul_of_nonneg_left hcosUpper hx
    have hfactor : 0 ≤ 8-x^2 := by nlinarith [hxSq]
    have hgap := mul_nonneg (pow_nonneg hx 3) hfactor
    nlinarith [hsinLower]
  have hupper : Real.sin x ≤ T * Real.cos x := by
    have hcosX : 1-X^2/2 ≤ Real.cos x := by linarith [hcosLower, hxSqX]
    calc
      Real.sin x ≤ x := hsinUpper
      _ ≤ X := hxX
      _ ≤ T*(1-X^2/2) := hcert
      _ ≤ T*Real.cos x := mul_le_mul_of_nonneg_left hcosX hT.le
  exact ⟨hcosPos, div_nonneg hsinNonneg hcosPos.le,
    (le_div_iff₀ hcosPos).2 hlinear, (div_le_iff₀ hcosPos).2 hupper⟩

/-- The first positive nonlinear tangent term is valid on the same entire
small-angle interval, including zero.  No sample or tangent API is used. -/
theorem small_angle_cubic_lower {x : ℝ} (hx : 0 ≤ x)
    (hquarter : x ≤ (1/4 : ℝ)) :
    x+x^3/3 ≤ Real.sin x / Real.cos x := by
  have hxSq : x^2 ≤ (1/4 : ℝ)^2 :=
    (sq_le_sq₀ hx (by norm_num : (0 : ℝ) ≤ 1/4)).2 hquarter
  have hcos := DiskCovering.Energy.Analytic.AnchoredTaylor.cosine_remainder_bounds (T := x) (t := x)
    (by simpa only [abs_of_nonneg hx] using (le_rfl : x ≤ x))
  have hcosLower : 1-x^2/2 ≤ Real.cos x := by linarith [hcos.2]
  have hcosUpper : Real.cos x ≤ 1-x^2/2+x^4/24 := by nlinarith [hcos.1]
  have hcosPos : 0 < Real.cos x := by nlinarith [hcosLower, hxSq]
  have hsinError := DiskCovering.Energy.Analytic.AnchoredTaylor.sine_linear_error x
  rw [abs_of_nonneg hx] at hsinError
  have hsinLower : x-x^3/6 ≤ Real.sin x := by
    have h := (abs_le.mp hsinError).1
    linarith
  have hcoefficient : 0 ≤ x+x^3/3 :=
    add_nonneg hx (div_nonneg (pow_nonneg hx 3) (by norm_num))
  have hfactor : 0 ≤ 9-x^2 := by nlinarith [hxSq]
  have hgap : 0 ≤ x^5*(9-x^2)/72 :=
    div_nonneg (mul_nonneg (pow_nonneg hx 5) hfactor) (by norm_num)
  have hpoly : (x-x^3/6)-(x+x^3/3)*(1-x^2/2+x^4/24) =
      x^5*(9-x^2)/72 := by ring
  have hpolynomial : (x+x^3/3)*(1-x^2/2+x^4/24) ≤ x-x^3/6 := by
    apply sub_nonneg.mp
    rw [hpoly]
    exact hgap
  apply (le_div_iff₀ hcosPos).2
  exact (mul_le_mul_of_nonneg_left hcosUpper hcoefficient).trans
    (hpolynomial.trans hsinLower)

end

end DiskCovering.N24.Lower.Energy.CircleTangentBounds
