module

public import DiskCovering.Geometry.Wheel.WheelAreaCalculus
public import DiskCovering.Geometry.Wheel.WheelArcCalculus
public import DiskCovering.Geometry.Wheel.DirectArcArea
public import DiskCovering.Geometry.Circle.ClippedChord

@[expose] public section

/-!

Continuous two-angle support for an actual curved cell. The endpoint vectors,
covering distances, center normalization, and cosine identity all refer to the
same center and the same two unit-circle endpoints. The small-angle clipping
step is proved, rather than assuming equal endpoint radii.

The final pointwise conclusion concerns the explicit oriented arc-area
expression. `FiniteWheelArea` uses a signed cyclic identity to bypass a
measure decomposition; actual Voronoi extraction remains a separate task.

-/

namespace DiskCovering.Geometry.Wheel.WheelPriceSupport
open DiskCovering.Geometry.Basic (dot length length_le_of_sq_le length_nonneg length_sq sqNorm vsub)

open DiskCovering.Geometry.Wheel.WheelScalarAlgebra DiskCovering.Geometry.Wheel.WheelAreaCalculus DiskCovering.Geometry.Wheel.WheelArcCalculus
noncomputable section

def priceLambda (r : ℝ) : ℝ := (r ^ 2 + 2 * r - 1) / 4

def priceMu (r : ℝ) : ℝ := (r ^ 2 - 8 * r + 3) / (2 * (1 - 2 * r))

theorem priceMu_neg {r : ℝ}
    (hrlo : (789 : ℝ) / 2000 ≤ r) (hrhi : r < 1 / 2) :
    priceMu r < 0 := by
  have hn := endpoint_derivative_negative hrlo hrhi.le
  have hd : 0 < 2 * (1 - 2 * r) := by linarith
  exact div_neg_of_neg_of_pos (by linarith) hd

def shortAnglePart (r a : ℝ) : ℝ := r ^ 2 * Real.sin a / 2 - priceLambda r * a

theorem hasDerivAt_shortAnglePart (r a : ℝ) :
    HasDerivAt (shortAnglePart r) (r ^ 2 * Real.cos a / 2 - priceLambda r) a := by
  unfold shortAnglePart
  convert (((Real.hasDerivAt_sin a).const_mul (r ^ 2)).div_const 2).sub
    ((hasDerivAt_id a).const_mul (priceLambda r)) using 1 <;> first | rfl | ring

theorem shortAnglePart_monotoneOn {r : ℝ} (hrhalf : r ≤ 1 / 2) :
    MonotoneOn (shortAnglePart r) (Set.Icc (0 : ℝ) (Real.pi / 3)) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (by fun_prop [shortAnglePart])
    (fun a _ => (hasDerivAt_shortAnglePart r a).hasDerivWithinAt)
  intro a ha
  have ha' : 0 < a ∧ a < Real.pi / 3 := by simpa only [interior_Icc, Set.mem_Ioo] using ha
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi ha'.1.le
    (by linarith [Real.pi_pos] : Real.pi / 3 ≤ Real.pi) ha'.2.le
  rw [Real.cos_pi_div_three] at hc
  have hm := mul_le_mul_of_nonneg_left hc (sq_nonneg r)
  unfold priceLambda
  nlinarith [hm, hrhalf]

theorem shortAnglePart_le_clipped {r a : ℝ}
    (hrhalf : r ≤ 1 / 2) (ha0 : 0 ≤ a) :
    shortAnglePart r a ≤ shortAnglePart r (max a (Real.pi / 3)) := by
  by_cases ha : a ≤ Real.pi / 3
  · rw [max_eq_right ha]
    exact shortAnglePart_monotoneOn hrhalf ⟨ha0, ha⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ ha
  · rw [max_eq_left (le_of_not_ge ha)]

def pricedSector (r lam mu a : ℝ) : ℝ :=
  curvedSector r a - lam * a - mu * arcAngle r a / 2

def pricedFirst (r lam mu a : ℝ) : ℝ :=
  sectorFirst r a - lam - mu * arcFirst r a / 2

def pricedSecond (r mu a : ℝ) : ℝ :=
  sectorSecondFormula r a - mu * arcSecond r a / 2

theorem hasDerivAt_pricedSector {r : ℝ}
    (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2) (lam mu a : ℝ) :
    HasDerivAt (pricedSector r lam mu) (pricedFirst r lam mu a) a := by
  have h := ((hasDerivAt_curvedSector hr0 hrhalf a).sub
    ((hasDerivAt_id a).const_mul lam)).sub
    (((hasDerivAt_arcAngle hr0 hrhalf a).const_mul mu).div_const 2)
  convert h using 1 <;> first | rfl | (simp only [pricedFirst]; ring)

theorem hasDerivAt_pricedFirst {r : ℝ}
    (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2) (lam mu a : ℝ) :
    HasDerivAt (pricedFirst r lam mu) (pricedSecond r mu a) a := by
  have h := ((hasDerivAt_sectorFirst hr0 hrhalf a).sub_const lam).sub
    (((hasDerivAt_arcFirst hr0 hrhalf a).const_mul mu).div_const 2)
  convert h using 1 <;> rfl

theorem pricedSector_concaveOn {r mu : ℝ}
    (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2) (hmu : mu ≤ 0) (lam : ℝ) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) Real.pi) (pricedSector r lam mu) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (by fun_prop [pricedSector, curvedSector, arcAngle])
    (fun a _ => (hasDerivAt_pricedSector hr0 hrhalf lam mu a).hasDerivWithinAt)
    (fun a _ => (hasDerivAt_pricedFirst hr0 hrhalf lam mu a).hasDerivWithinAt)
  intro a ha
  have ha' : 0 < a ∧ a < Real.pi := by simpa only [interior_Icc, Set.mem_Ioo] using ha
  have hF := sectorSecondFormula_nonpos hr0 hrhalf ha'.1.le ha'.2.le
  have hf := arcSecond_nonpos hr0 hrhalf ha'.1.le ha'.2.le
  have hm := mul_nonneg_of_nonpos_of_nonpos hmu hf
  unfold pricedSecond
  linarith

/-- A proved derivative value at one anchor yields the full closed-interval
maximum. The input is a scalar identity, not a supplied maximality assertion. -/
theorem pricedSector_le_anchor {r mu lam a0 a : ℝ}
    (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2) (hmu : mu ≤ 0)
    (ha0 : a0 ∈ Set.Icc (0 : ℝ) Real.pi) (ha : a ∈ Set.Icc (0 : ℝ) Real.pi)
    (hcritical : pricedFirst r lam mu a0 = 0) :
    pricedSector r lam mu a ≤ pricedSector r lam mu a0 := by
  have hconc := pricedSector_concaveOn hr0 hrhalf hmu lam
  have hd : HasDerivAt (pricedSector r lam mu) 0 a0 := by
    simpa only [hcritical] using hasDerivAt_pricedSector hr0 hrhalf lam mu a0
  by_cases hright : a0 < a
  · have hs := hconc.slope_le_of_hasDerivAt ha0 ha hright hd
    rw [slope_def_field] at hs
    have hnum : pricedSector r lam mu a - pricedSector r lam mu a0 ≤ 0 := by
      simpa using (div_le_iff₀ (sub_pos.mpr hright)).mp hs
    linarith
  · by_cases hleft : a < a0
    · have hs := hconc.le_slope_of_hasDerivAt ha ha0 hleft hd
      rw [slope_def_field] at hs
      have hnum : 0 ≤ pricedSector r lam mu a0 - pricedSector r lam mu a := by
        simpa using (le_div_iff₀ (sub_pos.mpr hleft)).mp hs
      linarith
    · have heq : a = a0 := le_antisymm (le_of_not_gt hright) (le_of_not_gt hleft)
      rw [heq]

theorem curvedSector_eq_segment {r a : ℝ}
    (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2) :
    curvedSector r a = DiskCovering.Geometry.Wheel.WheelArcCalculus.segment (arcAngle r a / 2) + r ^ 2 * Real.sin a / 2 := by
  have hslo := Real.neg_one_le_sin (a / 2)
  have hshi := Real.sin_le_one (a / 2)
  have hlo := mul_le_mul_of_nonneg_left hslo hr0
  have hhi := mul_le_mul_of_nonneg_left hshi hr0
  have hxlo : -1 ≤ r * Real.sin (a / 2) := by nlinarith [hlo, hrhalf]
  have hxhi : r * Real.sin (a / 2) ≤ 1 := by nlinarith [hhi, hrhalf]
  unfold curvedSector DiskCovering.Geometry.Wheel.WheelArcCalculus.segment arcAngle
  rw [show 2 * Real.arcsin (r * Real.sin (a / 2)) / 2 =
    Real.arcsin (r * Real.sin (a / 2)) by ring]
  rw [Real.sin_arcsin hxlo hxhi, Real.cos_arcsin]
  simp only [mul_pow]

/-- Normalized centers really lie on the inner side of their boundary chord.
This uses the two actual endpoint distances, not an angle assumption. -/
theorem normalized_center_behind_chord {r u : ℝ} {center : Point}
    (hu0 : 0 ≤ u) (huhalf : u ≤ Real.pi / 2)
    (hnorm : sqNorm center ≤ 1 - r ^ 2)
    (hp : sqDist (Real.cos u, Real.sin u) center ≤ r ^ 2)
    (hm : sqDist (Real.cos u, -Real.sin u) center ≤ r ^ 2) :
    center.1 ≤ Real.cos u := by
  have hc0 : 0 ≤ Real.cos u := by
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], huhalf⟩
  have hcircle := Real.sin_sq_add_cos_sq u
  have hs : (Real.sin u) ^ 2 ≤ r ^ 2 := by
    unfold sqDist at hp hm
    dsimp at hp hm
    nlinarith [sq_nonneg (Real.cos u - center.1), sq_nonneg center.2]
  unfold sqNorm at hnorm
  nlinarith [sq_nonneg center.2]

/-- Actual determinant/Gram identity gives the triangle-area term even when
the endpoint radii differ. -/
theorem arcContribution_le_triangle_envelope {r alpha u : ℝ} {center : Point}
    (hr : 0 ≤ r) (ha0 : 0 ≤ alpha) (hapi : alpha ≤ Real.pi)
    (hu0 : 0 ≤ u) (huhalf : u ≤ Real.pi / 2)
    (hbehind : center.1 ≤ Real.cos u)
    (hp : sqDist (Real.cos u, Real.sin u) center ≤ r ^ 2)
    (hm : sqDist (Real.cos u, -Real.sin u) center ≤ r ^ 2)
    (hGram : dot (vsub (Real.cos u, Real.sin u) center)
        (vsub (Real.cos u, -Real.sin u) center) =
      length (vsub (Real.cos u, Real.sin u) center) *
        length (vsub (Real.cos u, -Real.sin u) center) * Real.cos alpha) :
    DiskCovering.Geometry.Wheel.DirectArcArea.arcContribution u center ≤ DiskCovering.Geometry.Wheel.WheelArcCalculus.segment u + r ^ 2 * Real.sin alpha / 2 := by
  let p := vsub (Real.cos u, Real.sin u) center
  let q := vsub (Real.cos u, -Real.sin u) center
  let a := length p
  let b := length q
  have ha : 0 ≤ a := length_nonneg _
  have hb : 0 ≤ b := length_nonneg _
  have har : a ≤ r := length_le_of_sq_le hr hp
  have hbr : b ≤ r := length_le_of_sq_le hr hm
  have hs0 : 0 ≤ Real.sin u :=
    Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_pos])
  have hsa0 : 0 ≤ Real.sin alpha := Real.sin_nonneg_of_nonneg_of_le_pi ha0 hapi
  have hdet : (2 * Real.sin u * (Real.cos u - center.1)) ^ 2 +
      (dot p q) ^ 2 = a ^ 2 * b ^ 2 := by
    dsimp [a, b]
    rw [length_sq, length_sq]
    dsimp [p, q, vsub, dot, sqNorm]
    ring
  have hscaled := congrArg (fun x : ℝ => (a * b) ^ 2 * x)
    (Real.sin_sq_add_cos_sq alpha)
  have hdetSq : (2 * Real.sin u * (Real.cos u - center.1)) ^ 2 =
      (a * b * Real.sin alpha) ^ 2 := by
    change dot p q = a * b * Real.cos alpha at hGram
    rw [hGram] at hdet
    nlinarith [hdet, hscaled]
  have hheight : 0 ≤ Real.cos u - center.1 := sub_nonneg.mpr hbehind
  have hleft : 0 ≤ 2 * Real.sin u * (Real.cos u - center.1) := by positivity
  have hright : 0 ≤ a * b * Real.sin alpha := by positivity
  have hdetEq : 2 * Real.sin u * (Real.cos u - center.1) =
      a * b * Real.sin alpha := by nlinarith [hdetSq, hleft, hright]
  have hab : a * b ≤ r ^ 2 := by
    calc
      a * b ≤ r * b := mul_le_mul_of_nonneg_right har hb
      _ ≤ r * r := mul_le_mul_of_nonneg_left hbr hr
      _ = r ^ 2 := by ring
  have hprod := mul_le_mul_of_nonneg_right hab hsa0
  unfold DiskCovering.Geometry.Wheel.DirectArcArea.arcContribution DiskCovering.Geometry.Wheel.WheelArcCalculus.segment
  nlinarith [hdetEq, hprod]

/-- The repaired pointwise support bound for actual normalized endpoint data.
The price lambda is fixed explicitly; mu may be any nonpositive value. -/
theorem arcContribution_le_clipped_support {r alpha u mu : ℝ} {center : Point}
    (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2) (hmu : mu ≤ 0)
    (ha0 : 0 ≤ alpha) (hapi : alpha ≤ Real.pi)
    (hu0 : 0 ≤ u) (huhalf : u ≤ Real.pi / 2)
    (hnorm : sqNorm center ≤ 1 - r ^ 2)
    (hp : sqDist (Real.cos u, Real.sin u) center ≤ r ^ 2)
    (hm : sqDist (Real.cos u, -Real.sin u) center ≤ r ^ 2)
    (hGram : dot (vsub (Real.cos u, Real.sin u) center)
        (vsub (Real.cos u, -Real.sin u) center) =
      length (vsub (Real.cos u, Real.sin u) center) *
        length (vsub (Real.cos u, -Real.sin u) center) * Real.cos alpha) :
    DiskCovering.Geometry.Wheel.DirectArcArea.arcContribution u center - priceLambda r * alpha - mu * u ≤
      pricedSector r (priceLambda r) mu (max alpha (Real.pi / 3)) := by
  let A := max alpha (Real.pi / 3)
  have hbehind := normalized_center_behind_chord hu0 huhalf hnorm hp hm
  have harea := arcContribution_le_triangle_envelope hr0 ha0 hapi hu0 huhalf
    hbehind hp hm hGram
  have hu : u ≤ arcAngle r A / 2 := by
    have h := Circle.ClippedChord.boundary_halfarc_le_clipped hr0 ha0 hapi hu0 huhalf hp hm hGram
    simpa [arcAngle, A] using h
  have hseg := pricedSegment_monotone hmu hu
  have hshort := shortAnglePart_le_clipped hrhalf ha0
  have hF := curvedSector_eq_segment (a := A) hr0 hrhalf
  change shortAnglePart r alpha ≤ shortAnglePart r A at hshort
  unfold shortAnglePart at hshort
  change DiskCovering.Geometry.Wheel.DirectArcArea.arcContribution u center - priceLambda r * alpha - mu * u ≤
    pricedSector r (priceLambda r) mu A
  unfold pricedSector
  rw [hF]
  linarith [harea, hseg, hshort]

end
end DiskCovering.Geometry.Wheel.WheelPriceSupport
