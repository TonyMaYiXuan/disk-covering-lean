module

public import DiskCovering.N16.Lower.Classification.PriceQ

@[expose] public section

/-! Continuous soundness of the near/far-anchor Q price cells. -/

set_option maxHeartbeats 0

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open DiskCovering
open DiskCovering.N16.Lower.Classification.Model
open scoped RealInnerProductSpace
open InnerProductGeometry

noncomputable section

/-- A checked near/far-anchor cell yields its strict edge price throughout
    the whole interval, for actual radii and witness rods. -/
theorem qCell_edge (c : QCell) (hc : qCellCheck c = true)
    (r θ₀ θ₁ a : ℝ) (b p x y : ℂ)
    (hr0 : 0 ≤ r) (hr : r ≤ 37/120) (ha0 : 0 ≤ a) (haCap : a ≤ 21143/100000)
    (hlo : (c.lo : ℝ) ≤ a) (hhi : a ≤ (c.hi : ℝ))
    (hθ : Real.cos (θ₁-θ₀) = Real.cos (2*Real.pi*a))
    (hnear : ‖pointComplex (circlePoint θ₀)-b‖ ≤ r)
    (hfar : ‖pointComplex (circlePoint θ₁)-b‖ ≤ 3*r)
    (hpb : ‖p-b‖ ≤ r) (hxp : ‖x-p‖ ≤ r) (hyp : ‖y-p‖ ≤ r)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    |Complex.arg (y/x)| < 2*Real.pi*(865/1000-3*a) := by
  rcases qCell_sound c hc with
    ⟨hcLo, hcOrder, hcHi, hw0, hw1, hC0, hs0, hRad0, hTC,
      hNorm, hRad, hMargin, hCos, hSin⟩
  let lam : ℝ := c.weight
  let q₀ := pointComplex (circlePoint θ₀)
  let q₁ := pointComplex (circlePoint θ₁)
  have hloPi : 2*Real.pi*(c.lo : ℝ) ≤ 2*Real.pi*a :=
    mul_le_mul_of_nonneg_left hlo (by positivity)
  have hcosMono : Real.cos (2*Real.pi*a) ≤ Real.cos (2*Real.pi*(c.lo : ℝ)) := by
    apply Real.strictAntiOn_cos.antitoneOn
      (show 2*Real.pi*(c.lo : ℝ) ∈ Set.Icc 0 Real.pi by
        constructor
        · positivity
        · nlinarith [Real.pi_pos])
      (show 2*Real.pi*a ∈ Set.Icc 0 Real.pi by
        constructor
        · positivity
        · nlinarith [Real.pi_pos]) hloPi
  have hcosBound : Real.cos (θ₁-θ₀) ≤ (c.cosUpper : ℝ) := by
    rw [hθ]
    linarith
  have hfactor : 0 ≤ 2*lam*(1-lam) := by
    dsimp [lam]
    exact mul_nonneg (mul_nonneg (by norm_num) hw0) (sub_nonneg.mpr hw1)
  have hmul := mul_le_mul_of_nonneg_left hcosBound hfactor
  have hnormSq : ‖lam • q₀+(1-lam) • q₁‖^2 ≤ (c.normUpper : ℝ)^2 := by
    have hs := weighted_circle_norm_sq θ₀ θ₁ lam
    change ‖lam • q₀+(1-lam) • q₁‖^2 =
      lam^2+(1-lam)^2+2*lam*(1-lam)*Real.cos (θ₁-θ₀) at hs
    rw [hs]
    dsimp [lam] at *
    nlinarith
  have hsum : ‖lam • q₀+(1-lam) • q₁‖ ≤ (c.normUpper : ℝ) := by
    nlinarith [norm_nonneg (lam • q₀+(1-lam) • q₁)]
  have hfactorR : 0 ≤ 9-8*lam := by dsimp [lam]; linarith
  have hr2 : r^2 ≤ (37/120 : ℝ)^2 := by nlinarith
  have hmulR := mul_le_mul_of_nonneg_left hr2 hfactorR
  have hstrict : (9-8*lam)*r^2 <
      1+(c.radial : ℝ)^2-2*(c.normUpper : ℝ)*c.radial := by
    dsimp [lam] at *
    linarith
  have hb := owner_norm_of_weighted_anchors q₀ q₁ b r lam _ _ hr0 hw0 hw1 hTC
    (pointComplex_circle_norm θ₀) (pointComplex_circle_norm θ₁) hnear hfar hsum hstrict
  have hnorm : ‖b‖ ≤ ‖p‖+r := by
    have h := norm_add_le p (b-p)
    have he : p+(b-p) = b := by ring
    rw [he, norm_sub_rev] at h
    linarith
  have hpr : r < ‖p‖ := by nlinarith
  have hpLower : (c.radial : ℝ)-37/120 ≤ ‖p‖ := by linarith
  let β : ℝ := Real.pi*(865/1000-3*(c.hi : ℝ))
  have hβ0 : 0 ≤ β := by
    apply mul_nonneg (le_of_lt Real.pi_pos)
    linarith
  have hβhalf : β ≤ Real.pi/2 := by
    have hh := mul_le_mul_of_nonneg_left (show 865/1000-3*(c.hi : ℝ) ≤ 1/2 by linarith)
      (le_of_lt Real.pi_pos)
    dsimp [β]
    nlinarith
  have hsinArg : 2*Real.pi*(((865/1000-3*c.hi)/2 : ℚ) : ℝ) = β := by
    dsimp [β]
    push_cast
    ring
  rw [hsinArg] at hSin
  have hp2 : ((c.radial : ℝ)-37/120)^2 ≤ ‖p‖^2 := by
    nlinarith [norm_nonneg p]
  have hs2 : (c.sinLower : ℝ)^2 ≤ (Real.sin β)^2 := by nlinarith
  have hprod := mul_le_mul hp2 hs2 (sq_nonneg (c.sinLower : ℝ)) (sq_nonneg ‖p‖)
  have hmargin : r^2 < ‖p‖^2*(Real.sin β)^2 := by nlinarith
  have hax := angle_lt_of_close_sine x p r β hr0 hpr hxp hβ0 hβhalf hmargin
  have hay := angle_lt_of_close_sine y p r β hr0 hpr hyp hβ0 hβhalf hmargin
  have ht := angle_le_angle_add_angle y p x
  have hang : angle y x < 2*β := by
    rw [angle_comm p x] at ht
    linarith
  rw [Complex.angle_eq_abs_arg hy0 hx0] at hang
  have hHiPi : 0 ≤ 6*Real.pi*((c.hi : ℝ)-a) :=
    mul_nonneg (by positivity) (by linarith)
  dsimp [β] at hang
  nlinarith

end
end DiskCovering.N16.Lower.Classification
