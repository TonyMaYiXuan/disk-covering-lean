module

public import DiskCovering.N16.Lower.Classification.PriceGGeometry
public import DiskCovering.N16.Lower.Classification.PriceLGeometry
public import DiskCovering.N16.Lower.Classification.Geometry

@[expose] public section

/-! The G cone price on the whole actual anchor-span range. -/

set_option maxHeartbeats 0

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)

open DiskCovering.N16.Root

open DiskCovering
open DiskCovering.N16.Lower.Classification.Model
open scoped RealInnerProductSpace
open InnerProductGeometry

noncomputable section

/-- The same real `2r` cone has the G affine price for both the small
single-anchor interval and every checked two-anchor interval. -/
theorem two_anchor_cone_G (r θ₀ θ₁ a : ℝ) (b x : ℂ)
    (hr0 : 0 ≤ r) (hr : r ≤ 37/120) (ha0 : 0 ≤ a) (haCap : a ≤ 9974/100000)
    (hθ : θ₁-θ₀ = 2*Real.pi*a)
    (h₀ : ‖pointComplex (circlePoint θ₀)-b‖ ≤ r)
    (h₁ : ‖pointComplex (circlePoint θ₁)-b‖ ≤ r)
    (hxb : ‖x-b‖ ≤ 2*r) :
    angle x b < Real.pi*(5766/10000-(17/5)*a) := by
  by_cases ha : a ≤ 383/17000
  · have hself : ‖b-b‖ ≤ r := by simpa using hr0
    have hprecise := lCell_cones_precise (lCells 0) (lCells_checked 0)
      r θ₀ θ₀ 0 b x b hr0 hr (by norm_num) (by norm_num)
      (by norm_num [lCells]) (by norm_num [lCells]) (by ring)
      h₀ h₀ hxb hself
    have hnum : ((lCells 0).angleG : ℝ)+((lCells 0).angleD : ℝ) < 4975/10000 := by
      norm_num [lCells]
    have hangle0 := angle_nonneg b b
    have hmargin : 0 < 5766/10000-(17/5)*a-
      (((lCells 0).angleG : ℝ)+((lCells 0).angleD : ℝ)) := by linarith
    have hm := mul_pos Real.pi_pos hmargin
    nlinarith
  · have haLarge : 383/17000 ≤ a := le_of_lt (lt_of_not_ge ha)
    obtain ⟨i, hlo, hhi⟩ := gCells_cover a haLarge haCap
    exact gCell_cone (gCells i) (gCells_checked i) r θ₀ θ₁ a b x
      hr0 hr ha0 haCap hlo hhi hθ h₀ h₁ hxb

/-- Any actual two-anchor span on the short half-circle is strictly inside
G's checked range. The bound uses the exact real N16 radius, not the looser
`37/120` envelope. -/
theorem twoCore_anchor_span_cap (ρ : ℝ) (s : TwoCoreInput ρ)
    (θ₀ θ₁ a : ℝ) (b : Point) (ha0 : 0 ≤ a) (haHalf : a ≤ 1/2)
    (hθ : θ₁-θ₀ = 2*Real.pi*a)
    (h₀ : length (vsub (circlePoint θ₀) b) ≤ ρ)
    (h₁ : length (vsub (circlePoint θ₁) b) ≤ ρ) :
    a < 9974/100000 := by
  let q₀ := circlePoint θ₀
  let q₁ := circlePoint θ₁
  have h₀' : length (vsub q₀ b) ≤ ρ := h₀
  have h₁' : length (vsub b q₁) ≤ ρ := by
    rw [length_vsub_swap]
    exact h₁
  have htri := length_vsub_triangle q₀ b q₁
  have hlen : length (vsub q₀ q₁) ≤ 2*ρ := by linarith
  have hc := Real.cos_sub θ₁ θ₀
  have hcos : Real.cos (θ₁-θ₀) = Real.cos (2*Real.pi*a) := by rw [hθ]
  have h₀id := Real.cos_sq_add_sin_sq θ₀
  have h₁id := Real.cos_sq_add_sin_sq θ₁
  have hdouble := Real.cos_two_mul_eq_one_sub (Real.pi*a)
  have he : 2*(Real.pi*a) = 2*Real.pi*a := by ring
  rw [he] at hdouble
  have hsq : length (vsub q₀ q₁)^2 = 4*(Real.sin (Real.pi*a))^2 := by
    rw [length_sq]
    dsimp [sqNorm, vsub, q₀, q₁, circlePoint]
    nlinarith
  have hsin0 : 0 ≤ Real.sin (Real.pi*a) :=
    Real.sin_nonneg_of_mem_Icc ⟨by positivity, by nlinarith [Real.pi_pos]⟩
  have hlen0 := length_nonneg (vsub q₀ q₁)
  have hsinLen : 2*Real.sin (Real.pi*a) ≤ length (vsub q₀ q₁) := by nlinarith
  have hr : ρ < Real.sin (Real.pi*(9974/100000)) := by
    have hh := s.radius_lt.trans Classification.radius_lt_sin_boundary_arc
    norm_num [Classification.boundaryArcTurns] at hh ⊢
    exact hh
  have hsin : Real.sin (Real.pi*a) < Real.sin (Real.pi*(9974/100000)) := by linarith
  by_contra hn
  have haLow : (9974/100000 : ℝ) ≤ a := le_of_not_gt hn
  have hm := Real.sin_le_sin_of_le_of_le_pi_div_two
    (x := Real.pi*(9974/100000)) (y := Real.pi*a)
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    (mul_le_mul_of_nonneg_left haLow Real.pi_pos.le)
  linarith

/-- The G price on an actual short physical anchor span; its upper-domain
condition is derived from the exact radius instead of supplied separately. -/
theorem twoCore_two_anchor_cone_G (ρ : ℝ) (s : TwoCoreInput ρ)
    (θ₀ θ₁ a : ℝ) (b x : Point) (ha0 : 0 ≤ a) (haHalf : a ≤ 1/2)
    (hθ : θ₁-θ₀ = 2*Real.pi*a)
    (h₀ : length (vsub (circlePoint θ₀) b) ≤ ρ)
    (h₁ : length (vsub (circlePoint θ₁) b) ≤ ρ)
    (hxb : length (vsub x b) ≤ 2*ρ) :
    angle (pointComplex x) (pointComplex b) < Real.pi*(5766/10000-(17/5)*a) := by
  have hcap := (twoCore_anchor_span_cap ρ s θ₀ θ₁ a b ha0 haHalf hθ h₀ h₁).le
  have h₀' : ‖pointComplex (circlePoint θ₀)-pointComplex b‖ ≤ ρ := by
    rw [pointComplex_sub, pointComplex_norm]
    exact h₀
  have h₁' : ‖pointComplex (circlePoint θ₁)-pointComplex b‖ ≤ ρ := by
    rw [pointComplex_sub, pointComplex_norm]
    exact h₁
  have hxb' : ‖pointComplex x-pointComplex b‖ ≤ 2*ρ := by
    rw [pointComplex_sub, pointComplex_norm]
    exact hxb
  exact two_anchor_cone_G ρ θ₀ θ₁ a (pointComplex b) (pointComplex x)
    s.radius_nonneg (twoCore_radius_le_sharp ρ s) ha0 hcap hθ h₀' h₁' hxb'

end
end DiskCovering.N16.Lower.Classification
