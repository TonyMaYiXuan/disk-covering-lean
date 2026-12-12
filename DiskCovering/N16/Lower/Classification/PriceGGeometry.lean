module

public import DiskCovering.N16.Lower.Classification.PriceG

@[expose] public section

/-! Continuous two-radius cone soundness for a G price cell. -/

set_option maxHeartbeats 0

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open DiskCovering
open DiskCovering.N16.Lower.Classification.Model
open scoped RealInnerProductSpace
open InnerProductGeometry

noncomputable section

theorem gCell_cone (c : PriceCell) (hc : gCellCheck c = true)
    (r θ₀ θ₁ a : ℝ) (b x : ℂ)
    (hr0 : 0 ≤ r) (hr : r ≤ 37/120) (ha : 0 ≤ a) (haCap : a ≤ 9974/100000)
    (hlo : (c.lo : ℝ) ≤ a) (hhi : a ≤ (c.hi : ℝ))
    (hθ : θ₁-θ₀ = 2*Real.pi*a)
    (h₀ : ‖pointComplex (circlePoint θ₀)-b‖ ≤ r)
    (h₁ : ‖pointComplex (circlePoint θ₁)-b‖ ≤ r)
    (hxb : ‖x-b‖ ≤ 2*r) :
    angle x b < Real.pi*(5766/10000-(17/5)*a) := by
  rcases gCell_sound c hc with
    ⟨hcLo, hcOrder, hcHi, hs, hcR, hcC, hRad, hMargin, hCos, hSin⟩
  have hgap0 : 0 ≤ θ₁-θ₀ := by rw [hθ]; positivity
  have hgapPi : θ₁-θ₀ ≤ Real.pi := by nlinarith [Real.pi_pos]
  have hcosArg : 2*Real.pi*((c.lo/2 : ℚ) : ℝ) = Real.pi*(c.lo : ℝ) := by
    push_cast
    ring
  rw [hcosArg] at hCos
  have hloPi : Real.pi*(c.lo : ℝ) ≤ Real.pi*a :=
    mul_le_mul_of_nonneg_left hlo (le_of_lt Real.pi_pos)
  have hcosMono : Real.cos (Real.pi*a) ≤ Real.cos (Real.pi*(c.lo : ℝ)) := by
    apply Real.strictAntiOn_cos.antitoneOn
      (show Real.pi*(c.lo : ℝ) ∈ Set.Icc 0 Real.pi by
        constructor
        · positivity
        · nlinarith [Real.pi_pos])
      (show Real.pi*a ∈ Set.Icc 0 Real.pi by
        constructor
        · exact mul_nonneg (le_of_lt Real.pi_pos) ha
        · nlinarith [Real.pi_pos]) hloPi
  have hsum : ‖pointComplex (circlePoint θ₀)+pointComplex (circlePoint θ₁)‖ ≤
      2*(c.cosUpper : ℝ) := by
    rw [circle_sum_norm θ₀ θ₁ hgap0 hgapPi]
    have he : (θ₁-θ₀)/2 = Real.pi*a := by nlinarith [hθ]
    rw [he]
    linarith
  have hstrict : r^2 < 1+(c.radial : ℝ)^2-2*(c.cosUpper : ℝ)*c.radial := by nlinarith
  have hb := owner_norm_of_anchor_sum _ _ b r _ _ hr0 hcC
    (pointComplex_circle_norm θ₀) (pointComplex_circle_norm θ₁) h₀ h₁ hsum hstrict
  have hpr : 2*r < ‖b‖ := by linarith
  let β : ℝ := Real.pi*(5766/10000-(17/5)*(c.hi : ℝ))
  have hβ0 : 0 ≤ β := by
    apply mul_nonneg (le_of_lt Real.pi_pos)
    linarith
  have hβ2 : β ≤ Real.pi/2 := by
    have hh := mul_le_mul_of_nonneg_left
      (show 5766/10000-(17/5)*(c.hi : ℝ) ≤ 1/2 by linarith) (le_of_lt Real.pi_pos)
    dsimp [β]
    nlinarith
  have hsinArg : 2*Real.pi*(((5766/10000-(17/5)*c.hi)/2 : ℚ) : ℝ) = β := by
    dsimp [β]
    push_cast
    ring
  rw [hsinArg] at hSin
  have hrad2 : (c.radial : ℝ)^2 ≤ ‖b‖^2 := by nlinarith [norm_nonneg b]
  have hs2 : (c.sinLower : ℝ)^2 ≤ (Real.sin β)^2 := by nlinarith
  have hprod := mul_le_mul hrad2 hs2 (sq_nonneg (c.sinLower : ℝ)) (sq_nonneg ‖b‖)
  have hmargin : (2*r)^2 < ‖b‖^2*(Real.sin β)^2 := by nlinarith
  have hang := angle_lt_of_close_sine x b (2*r) β (by linarith) hpr hxb hβ0 hβ2 hmargin
  have hHiPi : 0 ≤ Real.pi*(17/5)*((c.hi : ℝ)-a) :=
    mul_nonneg (by positivity) (by linarith)
  dsimp [β] at hang
  nlinarith

end
end DiskCovering.N16.Lower.Classification
