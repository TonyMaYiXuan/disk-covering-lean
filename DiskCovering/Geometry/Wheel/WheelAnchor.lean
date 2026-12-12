module

public import DiskCovering.Geometry.Wheel.WheelPriceSupport

@[expose] public section

/-!

Exact regular-wheel anchor identities and the closed pointwise support bound.
Every anchor value and critical derivative follows from the one exact radius
equation r*(1+2*cos(2*t))=1. No derivative sign, tangent slope, special-angle
value, or global maximality assertion is accepted as an input.

-/

namespace DiskCovering.Geometry.Wheel.WheelAnchor
open DiskCovering.Geometry.Basic (dot length sqNorm vsub)

open DiskCovering.Geometry.Wheel.WheelScalarAlgebra DiskCovering.Geometry.Wheel.WheelAreaCalculus DiskCovering.Geometry.Wheel.WheelArcCalculus DiskCovering.Geometry.Wheel.WheelPriceSupport
noncomputable section

theorem triple_relations {r t : ℝ}
    (hroot : r * (1 + 2 * Real.cos (2 * t)) = 1) :
    r * Real.sin (3 * t) = Real.sin t ∧
      r * Real.cos (3 * t) = (1 - 2 * r) * Real.cos t := by
  have hs : Real.sin (3 * t) = Real.sin t * (1 + 2 * Real.cos (2 * t)) := by
    rw [show 3 * t = t + 2 * t by ring, Real.sin_add,
      Real.sin_two_mul, Real.cos_two_mul]
    ring
  have hc : Real.cos (3 * t) = Real.cos t * (2 * Real.cos (2 * t) - 1) := by
    rw [show 3 * t = t + 2 * t by ring, Real.cos_add,
      Real.sin_two_mul, Real.cos_two_mul_eq_one_sub]
    ring
  constructor
  · rw [hs]
    calc
      r * (Real.sin t * (1 + 2 * Real.cos (2 * t))) =
          Real.sin t * (r * (1 + 2 * Real.cos (2 * t))) := by ring
      _ = Real.sin t := by rw [hroot]; ring
  · rw [hc]
    have hcoeff : r * (2 * Real.cos (2 * t) - 1) = 1 - 2 * r := by linarith
    calc
      r * (Real.cos t * (2 * Real.cos (2 * t) - 1)) =
          (r * (2 * Real.cos (2 * t) - 1)) * Real.cos t := by ring
      _ = _ := by rw [hcoeff]

theorem anchor_root {r t : ℝ} (ht0 : 0 ≤ t) (hthi : t ≤ Real.pi / 6)
    (hroot : r * (1 + 2 * Real.cos (2 * t)) = 1) :
    Real.sqrt (1 - r ^ 2 * (Real.sin (3 * t)) ^ 2) = Real.cos t := by
  have hs := (triple_relations hroot).1
  have hs2 := congrArg (fun x : ℝ => x ^ 2) hs
  have hrad : 1 - r ^ 2 * (Real.sin (3 * t)) ^ 2 = (Real.cos t) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq t, hs2]
  have hc0 : 0 ≤ Real.cos t := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> linarith [Real.pi_pos]
  rw [hrad, Real.sqrt_sq_eq_abs, abs_of_nonneg hc0]

theorem anchor_arcAngle {r t : ℝ} (ht0 : 0 ≤ t) (hthi : t ≤ Real.pi / 6)
    (hroot : r * (1 + 2 * Real.cos (2 * t)) = 1) :
    arcAngle r (6 * t) = 2 * t := by
  unfold arcAngle
  rw [show 6 * t / 2 = 3 * t by ring, (triple_relations hroot).1,
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

theorem anchor_arcFirst {r t : ℝ}
    (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2)
    (ht0 : 0 ≤ t) (hthi : t ≤ Real.pi / 6)
    (hroot : r * (1 + 2 * Real.cos (2 * t)) = 1) :
    arcFirst r (6 * t) = 1 - 2 * r := by
  have hq := anchor_root ht0 hthi hroot
  have hqpos := (actual_root_bounds hr0 hrhalf (Real.cos_sq_add_sin_sq (3 * t))).1
  rw [hq] at hqpos
  have hcne : Real.cos t ≠ 0 := ne_of_gt hqpos
  unfold arcFirst
  rw [show 6 * t / 2 = 3 * t by ring, hq, (triple_relations hroot).2]
  exact mul_div_cancel_right₀ (1 - 2 * r) hcne

private theorem anchor_derivative_algebra {r C : ℝ}
    (hroot : r * (1 + 2 * C) = 1) :
    (1 - C) / 2 * (1 - 2 * r) + r ^ 2 * (4 * C ^ 3 - 3 * C) / 2 -
      priceLambda r = (r ^ 2 - 8 * r + 3) / 4 := by
  have hlinear : 2 * r * C = 1 - r := by linarith
  have hcube := congrArg (fun x : ℝ => C * x ^ 2) hlinear
  have hscaled := congrArg (fun x : ℝ => r * x) hlinear
  unfold priceLambda
  nlinarith [hcube, hscaled]

theorem anchor_sectorFirst_sub_lambda {r t : ℝ}
    (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2)
    (ht0 : 0 ≤ t) (hthi : t ≤ Real.pi / 6)
    (hroot : r * (1 + 2 * Real.cos (2 * t)) = 1) :
    sectorFirst r (6 * t) - priceLambda r = (r ^ 2 - 8 * r + 3) / 4 := by
  have hfactor : sectorFirst r (6 * t) =
      (r * Real.sin (3 * t)) ^ 2 * arcFirst r (6 * t) +
        r ^ 2 * Real.cos (6 * t) / 2 := by
    unfold sectorFirst arcFirst
    rw [show 6 * t / 2 = 3 * t by ring]
    ring
  have hs2 : (Real.sin t) ^ 2 = (1 - Real.cos (2 * t)) / 2 := by
    rw [Real.cos_two_mul_eq_one_sub]
    ring
  have hc6 : Real.cos (6 * t) =
      4 * (Real.cos (2 * t)) ^ 3 - 3 * Real.cos (2 * t) := by
    rw [show 6 * t = 3 * (2 * t) by ring, Real.cos_three_mul]
  rw [hfactor, (triple_relations hroot).1,
    anchor_arcFirst hr0 hrhalf ht0 hthi hroot, hs2, hc6]
  exact anchor_derivative_algebra hroot

theorem anchor_pricedFirst {r t : ℝ}
    (hr0 : 0 ≤ r) (hrhalf : r < 1 / 2)
    (ht0 : 0 ≤ t) (hthi : t ≤ Real.pi / 6)
    (hroot : r * (1 + 2 * Real.cos (2 * t)) = 1) :
    pricedFirst r (priceLambda r) (priceMu r) (6 * t) = 0 := by
  have hd : 1 - 2 * r ≠ 0 := by linarith
  have hd' : 1 - r * 2 ≠ 0 := by linarith
  have hprice : priceMu r * (1 - 2 * r) / 2 = (r ^ 2 - 8 * r + 3) / 4 := by
    unfold priceMu
    field_simp [hd, hd']
    ring
  unfold pricedFirst
  rw [anchor_sectorFirst_sub_lambda hr0 hrhalf.le ht0 hthi hroot,
    anchor_arcFirst hr0 hrhalf.le ht0 hthi hroot, hprice]
  ring

theorem anchor_lambda {r t : ℝ}
    (hroot : r * (1 + 2 * Real.cos (2 * t)) = 1) :
    r ^ 2 * Real.cos (Real.pi - 4 * t) / 2 = priceLambda r := by
  have hlinear : 2 * r * Real.cos (2 * t) = 1 - r := by linarith
  have hsquare := congrArg (fun x : ℝ => x ^ 2) hlinear
  rw [Real.cos_pi_sub, show 4 * t = 2 * (2 * t) by ring, Real.cos_two_mul]
  unfold priceLambda
  nlinarith [hsquare]

theorem anchor_curvedSector {r t : ℝ}
    (ht0 : 0 ≤ t) (hthi : t ≤ Real.pi / 6)
    (hroot : r * (1 + 2 * Real.cos (2 * t)) = 1) :
    curvedSector r (6 * t) =
      t - Real.sin (2 * t) / 2 + r ^ 2 * Real.sin (6 * t) / 2 := by
  unfold curvedSector
  rw [show 6 * t / 2 = 3 * t by ring, anchor_root ht0 hthi hroot,
    (triple_relations hroot).1,
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    Real.sin_two_mul]
  ring

theorem anchor_area_identity {r t : ℝ}
    (ht0 : 0 ≤ t) (hthi : t ≤ Real.pi / 6)
    (hroot : r * (1 + 2 * Real.cos (2 * t)) = 1) :
    r ^ 2 * Real.sin (2 * t) + r ^ 2 * Real.sin (Real.pi - 4 * t) +
      curvedSector r (6 * t) = t := by
  have hs4 : Real.sin (4 * t) = 2 * Real.sin (2 * t) * Real.cos (2 * t) := by
    rw [show 4 * t = 2 * (2 * t) by ring, Real.sin_two_mul]
  have hc4 : Real.cos (4 * t) = 2 * (Real.cos (2 * t)) ^ 2 - 1 := by
    calc
      Real.cos (4 * t) = Real.cos (2 * (2 * t)) := by congr 1; ring
      _ = _ := Real.cos_two_mul (2 * t)
  have hs6 : Real.sin (6 * t) =
      4 * Real.sin (2 * t) * (Real.cos (2 * t)) ^ 2 - Real.sin (2 * t) := by
    calc
      Real.sin (6 * t) = Real.sin (4 * t + 2 * t) := by congr 1; ring
      _ = _ := by rw [Real.sin_add, hs4, hc4]; ring
  have hcombo : Real.sin (2 * t) + Real.sin (4 * t) + Real.sin (6 * t) / 2 =
      Real.sin (2 * t) / 2 * (1 + 2 * Real.cos (2 * t)) ^ 2 := by
    rw [hs4, hs6]
    ring
  have harea : r ^ 2 * (Real.sin (2 * t) + Real.sin (4 * t) +
      Real.sin (6 * t) / 2) = Real.sin (2 * t) / 2 := by
    rw [hcombo]
    calc
      r ^ 2 * (Real.sin (2 * t) / 2 * (1 + 2 * Real.cos (2 * t)) ^ 2) =
          Real.sin (2 * t) / 2 * (r * (1 + 2 * Real.cos (2 * t))) ^ 2 := by ring
      _ = _ := by rw [hroot]; ring
  rw [Real.sin_pi_sub, anchor_curvedSector ht0 hthi hroot]
  nlinarith [harea]

/-- Closed pointwise support at the actual regular-wheel anchor. This is the
inequality summed over the outer cells. All prices and anchor derivatives
have now been discharged by exact algebra and continuous concavity. -/
theorem arcContribution_le_regular_support {r t alpha u : ℝ} {center : Point}
    (hrlo : (789 : ℝ) / 2000 ≤ r) (hrhalf : r < 1 / 2)
    (ht0 : 0 ≤ t) (hthi : t ≤ Real.pi / 6)
    (hroot : r * (1 + 2 * Real.cos (2 * t)) = 1)
    (ha0 : 0 ≤ alpha) (hapi : alpha ≤ Real.pi)
    (hu0 : 0 ≤ u) (huhalf : u ≤ Real.pi / 2)
    (hnorm : sqNorm center ≤ 1 - r ^ 2)
    (hp : sqDist (Real.cos u, Real.sin u) center ≤ r ^ 2)
    (hm : sqDist (Real.cos u, -Real.sin u) center ≤ r ^ 2)
    (hGram : dot (vsub (Real.cos u, Real.sin u) center)
        (vsub (Real.cos u, -Real.sin u) center) =
      length (vsub (Real.cos u, Real.sin u) center) *
        length (vsub (Real.cos u, -Real.sin u) center) * Real.cos alpha) :
    DiskCovering.Geometry.Wheel.DirectArcArea.arcContribution u center ≤ curvedSector r (6 * t) +
      priceLambda r * (alpha - 6 * t) + priceMu r * (u - t) := by
  have hr0 : 0 ≤ r := by linarith
  have hmu := (priceMu_neg hrlo hrhalf).le
  have hcell := arcContribution_le_clipped_support hr0 hrhalf.le hmu
    ha0 hapi hu0 huhalf hnorm hp hm hGram
  have ha : max alpha (Real.pi / 3) ∈ Set.Icc (0 : ℝ) Real.pi := by
    constructor
    · exact le_trans ha0 (le_max_left _ _)
    · exact max_le hapi (by linarith [Real.pi_pos])
  have ht : 6 * t ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
  have hmax := pricedSector_le_anchor hr0 hrhalf.le hmu ht ha
    (anchor_pricedFirst hr0 hrhalf ht0 hthi hroot)
  have hbound := hcell.trans hmax
  unfold pricedSector at hbound
  rw [anchor_arcAngle ht0 hthi hroot] at hbound
  linarith

end
end DiskCovering.Geometry.Wheel.WheelAnchor
