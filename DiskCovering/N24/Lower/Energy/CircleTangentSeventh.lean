module

public import Mathlib.Analysis.Real.Pi.Bounds
public import DiskCovering.N24.Lower.Energy.CircleTangentBounds
public import DiskCovering.Energy.Analytic.TrigonometricQuartic

@[expose] public section

/-!
# A seventh-order endpoint bound for an entire tangent interval

The existing seventh-order Taylor remainder bounds sine and cosine at one
rational endpoint. Actual sine monotonicity and cosine antitonicity then
cover every point in the interval. An endpoint calculation is not treated
as a sample of the unknown angle; its interval coverage is proved below.

At X=121/500, the exact scalar condition holds with T=123419/500000.
This file does not alter any existing finite certificate mode.
-/

namespace DiskCovering.N24.Lower.Energy.CircleTangentSeventh

noncomputable section

def sineUpper (x : ℝ) : ℝ := x-x^3/6+x^5/120-x^7/5040+x^8/40320

def cosineLower (x : ℝ) : ℝ := 1-x^2/2+x^4/24-x^6/720-x^8/40320

theorem sine_le_upper {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ sineUpper x := by
  have h := DiskCovering.Energy.Analytic.TrigonometricQuartic.seventh_error (Real.pi/2) (-x)
  have ha : Real.cos (Real.pi/2+ -x) = Real.sin x := by
    rw [Real.cos_add]
    simp only [Real.cos_pi_div_two,Real.sin_pi_div_two,Real.sin_neg,
      zero_mul,one_mul,zero_sub,neg_neg]
  have hp : DiskCovering.Energy.Analytic.TrigonometricQuartic.cosineSeventh (Real.pi/2) (-x) =
      x-x^3/6+x^5/120-x^7/5040 := by
    simp only [DiskCovering.Energy.Analytic.TrigonometricQuartic.cosineSeventh,Real.cos_pi_div_two,
      Real.sin_pi_div_two,zero_mul,one_mul]
    ring
  rw [ha,hp,abs_neg,abs_of_nonneg hx] at h
  have hu := (abs_le.mp h).2
  dsimp [sineUpper]
  linarith

theorem lower_le_cosine {x : ℝ} (hx : 0 ≤ x) : cosineLower x ≤ Real.cos x := by
  have h := DiskCovering.Energy.Analytic.TrigonometricQuartic.seventh_error 0 x
  simp only [zero_add,DiskCovering.Energy.Analytic.TrigonometricQuartic.cosineSeventh,Real.cos_zero,
    Real.sin_zero,one_mul,zero_mul,sub_zero,abs_of_nonneg hx] at h
  have hl := (abs_le.mp h).1
  dsimp [cosineLower]
  linarith

/-- The lower estimates are the original division-safe bounds. Only the
upper estimate changes, and actual trigonometric monotonicity transports
the certified endpoint to the entire closed interval. -/
theorem small_angle_bounds {x X T : ℝ}
    (hx : 0 ≤ x) (hxX : x ≤ X) (hX : X ≤ 1/4)
    (hT : 0 < T) (hcert : sineUpper X ≤ T*cosineLower X) :
    0 < Real.cos x ∧ 0 ≤ Real.sin x / Real.cos x ∧
      x ≤ Real.sin x / Real.cos x ∧ Real.sin x / Real.cos x ≤ T := by
  have hX0 : 0 ≤ X := hx.trans hxX
  have hXSq : X^2 ≤ (1/4 : ℝ)^2 :=
    (sq_le_sq₀ hX0 (by norm_num : (0 : ℝ) ≤ 1/4)).2 hX
  have hwide : X ≤ (1 : ℝ)*(1-X^2/2) := by nlinarith
  have hb := DiskCovering.N24.Lower.Energy.CircleTangentBounds.small_angle_bounds hx hxX hX
    (by norm_num : (0 : ℝ) < 1) hwide
  have hsinMono : Real.sin x ≤ Real.sin X :=
    Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three]) hxX
  have hcosMono : Real.cos X ≤ Real.cos x :=
    Real.cos_le_cos_of_nonneg_of_le_pi hx (by linarith [Real.pi_gt_three]) hxX
  have hupper : Real.sin x ≤ T*Real.cos x := by
    calc
      Real.sin x ≤ Real.sin X := hsinMono
      _ ≤ sineUpper X := sine_le_upper hX0
      _ ≤ T*cosineLower X := hcert
      _ ≤ T*Real.cos X := mul_le_mul_of_nonneg_left (lower_le_cosine hX0) hT.le
      _ ≤ T*Real.cos x := mul_le_mul_of_nonneg_left hcosMono hT.le
  exact ⟨hb.1,hb.2.1,hb.2.2.1,(div_le_iff₀ hb.1).2 hupper⟩

end

end DiskCovering.N24.Lower.Energy.CircleTangentSeventh
