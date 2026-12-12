module

public import DiskCovering.N16.Lower.Classification.PriceL

@[expose] public section

/-! Continuous two-cone soundness of an L price cell. -/

set_option maxHeartbeats 0

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open DiskCovering
open DiskCovering.N16.Lower.Classification.Model
open scoped RealInnerProductSpace
open InnerProductGeometry

noncomputable section

/-- For a checked cell, both angular cones are bounded by that cell's
individual exact angle thresholds. -/
theorem lCell_cones_precise (c : LCell) (hc : lCellCheck c = true)
    (r θ₀ θ₁ a : ℝ) (b x y : ℂ)
    (hr0 : 0 ≤ r) (hr : r ≤ 37/120) (ha : 0 ≤ a) (haCap : a ≤ 9974/100000)
    (hlo : (c.lo : ℝ) ≤ a) (_hhi : a ≤ (c.hi : ℝ))
    (hθ : θ₁-θ₀ = 2*Real.pi*a)
    (h₀ : ‖pointComplex (circlePoint θ₀)-b‖ ≤ r)
    (h₁ : ‖pointComplex (circlePoint θ₁)-b‖ ≤ r)
    (hxb : ‖x-b‖ ≤ 2*r) (hyb : ‖y-b‖ ≤ r) :
    angle x b + angle y b < Real.pi*((c.angleG : ℝ)+(c.angleD : ℝ)) := by
  rcases lCell_sound c hc with
    ⟨hc0, hcOrder, hcHi, hcR, hcC, hRad, hg0, hg2, hsg0, hd0, hd2, hsd0,
      hMarginG, hMarginD, hPrice, hCos, hSinG, hSinD⟩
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
  have hb0 : 0 < ‖b‖ := by linarith
  have hprG : 2*r < ‖b‖ := by linarith
  have hprD : r < ‖b‖ := by linarith
  let βG : ℝ := Real.pi*(c.angleG : ℝ)
  let βD : ℝ := Real.pi*(c.angleD : ℝ)
  have hβG0 : 0 ≤ βG := mul_nonneg (le_of_lt Real.pi_pos) hg0
  have hβD0 : 0 ≤ βD := mul_nonneg (le_of_lt Real.pi_pos) hd0
  have hβG2 : βG ≤ Real.pi/2 := by
    have hh := mul_le_mul_of_nonneg_left hg2 (le_of_lt Real.pi_pos)
    dsimp [βG]
    nlinarith
  have hβD2 : βD ≤ Real.pi/2 := by
    have hh := mul_le_mul_of_nonneg_left hd2 (le_of_lt Real.pi_pos)
    dsimp [βD]
    nlinarith
  have hsGarg : 2*Real.pi*((c.angleG/2 : ℚ) : ℝ) = βG := by
    dsimp [βG]
    push_cast
    ring
  have hsDarg : 2*Real.pi*((c.angleD/2 : ℚ) : ℝ) = βD := by
    dsimp [βD]
    push_cast
    ring
  rw [hsGarg] at hSinG
  rw [hsDarg] at hSinD
  have hrad2 : (c.radial : ℝ)^2 ≤ ‖b‖^2 := by nlinarith [norm_nonneg b]
  have hsG2 : (c.sinG : ℝ)^2 ≤ (Real.sin βG)^2 := by nlinarith
  have hsD2 : (c.sinD : ℝ)^2 ≤ (Real.sin βD)^2 := by nlinarith
  have hpG := mul_le_mul hrad2 hsG2 (sq_nonneg (c.sinG : ℝ)) (sq_nonneg ‖b‖)
  have hpD := mul_le_mul hrad2 hsD2 (sq_nonneg (c.sinD : ℝ)) (sq_nonneg ‖b‖)
  have hmarginG : (2*r)^2 < ‖b‖^2*(Real.sin βG)^2 := by nlinarith
  have hmarginD : r^2 < ‖b‖^2*(Real.sin βD)^2 := by nlinarith
  have haG := angle_lt_of_close_sine x b (2*r) βG (by linarith) hprG hxb
    hβG0 hβG2 hmarginG
  have haD := angle_lt_of_close_sine y b r βD hr0 hprD hyb hβD0 hβD2 hmarginD
  dsimp [βG,βD] at haG haD
  nlinarith

/-- For an actual owner with two unit-anchor rods, the angular capacities
    of its `2r` and `r` cones satisfy the checked L affine price. -/
theorem lCell_cones (c : LCell) (hc : lCellCheck c = true)
    (r θ₀ θ₁ a : ℝ) (b x y : ℂ)
    (hr0 : 0 ≤ r) (hr : r ≤ 37/120) (ha : 0 ≤ a) (haCap : a ≤ 9974/100000)
    (hlo : (c.lo : ℝ) ≤ a) (hhi : a ≤ (c.hi : ℝ))
    (hθ : θ₁-θ₀ = 2*Real.pi*a)
    (h₀ : ‖pointComplex (circlePoint θ₀)-b‖ ≤ r)
    (h₁ : ‖pointComplex (circlePoint θ₁)-b‖ ≤ r)
    (hxb : ‖x-b‖ ≤ 2*r) (hyb : ‖y-b‖ ≤ r) :
    angle x b + angle y b < Real.pi*(5266/10000-(6/5)*a) := by
  have hprecise := lCell_cones_precise c hc r θ₀ θ₁ a b x y
    hr0 hr ha haCap hlo hhi hθ h₀ h₁ hxb hyb
  rcases lCell_sound c hc with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hprice, _, _, _⟩
  have hremaining : 0 < 5266/10000-(6/5)*a-((c.angleG : ℝ)+(c.angleD : ℝ)) := by
    linarith
  have hpositive := mul_pos Real.pi_pos hremaining
  nlinarith

end
end DiskCovering.N16.Lower.Classification
