module

public import DiskCovering.Geometry.Wheel.WheelScalarAlgebra
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

/-!

Actual calculus for the boundary-arc envelope f_r(a)=2*asin(r*sin(a/2))
and the unit-circle segment area S(u)=u-sin(u)*cos(u). These proofs are
independent of the Voronoi topology and use no assumed derivative or concavity.

-/

namespace DiskCovering.Geometry.Wheel.WheelArcCalculus

open DiskCovering.Geometry.Wheel.WheelScalarAlgebra
noncomputable section

def arcAngle (r a : ℝ) : ℝ := 2 * Real.arcsin (r * Real.sin (a / 2))

def arcFirst (r a : ℝ) : ℝ :=
  r * Real.cos (a / 2) / Real.sqrt (1 - r ^ 2 * (Real.sin (a / 2)) ^ 2)

def arcSecond (r a : ℝ) : ℝ :=
  -(r * (1 - r ^ 2) * Real.sin (a / 2)) /
    (2 * (Real.sqrt (1 - r ^ 2 * (Real.sin (a / 2)) ^ 2)) ^ 3)

theorem hasDerivAt_arcAngle {r : ℝ}
    (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2) (a : ℝ) :
    HasDerivAt (arcAngle r) (arcFirst r a) a := by
  let s := Real.sin (a / 2)
  let c := Real.cos (a / 2)
  let q := Real.sqrt (1 - r ^ 2 * s ^ 2)
  have hcircle : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  obtain ⟨hqpos, _, hq2⟩ := actual_root_bounds hr0 hrhalf hcircle
  have hrad : 0 < 1 - r ^ 2 * s ^ 2 := by rw [← hq2]; positivity
  have hm : r * s ≠ -1 := by
    intro h
    have hh : (r * s) ^ 2 = 1 := by rw [h]; norm_num
    nlinarith [hh, hrad]
  have hp : r * s ≠ 1 := by
    intro h
    have hh : (r * s) ^ 2 = 1 := by rw [h]; norm_num
    nlinarith [hh, hrad]
  have hhalf : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) a := by
    simpa using (hasDerivAt_id a).div_const 2
  have hs : HasDerivAt (fun x : ℝ => Real.sin (x / 2)) (c / 2) a := by
    convert hhalf.sin using 1
    dsimp [c]; ring
  have hinner : HasDerivAt (fun x : ℝ => r * Real.sin (x / 2)) (r * c / 2) a := by
    convert hs.const_mul r using 1
    ring
  have hArc : HasDerivAt
      (fun x : ℝ => Real.arcsin (r * Real.sin (x / 2)))
      ((1 / q) * (r * c / 2)) a := by
    convert (Real.hasDerivAt_arcsin hm hp).comp a hinner using 1 <;>
      first | rfl | simp only [q, s, mul_pow]
  convert hArc.const_mul 2 using 1 <;>
    first | rfl | (simp [arcFirst, c, q]; ring)

private theorem second_algebra {r s c q : ℝ}
    (hq : q ≠ 0) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hq2 : q ^ 2 = 1 - r ^ 2 * s ^ 2) :
    ((-r * s / 2) * q - (r * c) * (-(r ^ 2 * s * c) / (2 * q))) / q ^ 2 =
      -(r * (1 - r ^ 2) * s) / (2 * q ^ 3) := by
  calc
    _ = r * s * (-q ^ 2 + r ^ 2 * c ^ 2) / (2 * q ^ 3) := by
      field_simp [hq]
      ring
    _ = _ := by
      rw [hq2]
      have hsum : r ^ 2 * (c ^ 2 + s ^ 2) = r ^ 2 := by rw [hcircle]; ring
      have hcoeff : -(1 - r ^ 2 * s ^ 2) + r ^ 2 * c ^ 2 = -(1 - r ^ 2) := by
        nlinarith [hsum]
      rw [hcoeff]
      ring

theorem hasDerivAt_arcFirst {r : ℝ}
    (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2) (a : ℝ) :
    HasDerivAt (arcFirst r) (arcSecond r a) a := by
  let s := Real.sin (a / 2)
  let c := Real.cos (a / 2)
  let q := Real.sqrt (1 - r ^ 2 * s ^ 2)
  have hcircle : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  obtain ⟨hqpos, _, hq2⟩ := actual_root_bounds hr0 hrhalf hcircle
  have hqne : q ≠ 0 := ne_of_gt hqpos
  have hrad : 0 < 1 - r ^ 2 * s ^ 2 := by rw [← hq2]; positivity
  have hhalf : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) a := by
    simpa using (hasDerivAt_id a).div_const 2
  have hs : HasDerivAt (fun x : ℝ => Real.sin (x / 2)) (c / 2) a := by
    convert hhalf.sin using 1
    dsimp [c]; ring
  have hc : HasDerivAt (fun x : ℝ => Real.cos (x / 2)) (-s / 2) a := by
    convert hhalf.cos using 1
    dsimp [s]; ring
  have hnum : HasDerivAt (fun x : ℝ => r * Real.cos (x / 2)) (-r * s / 2) a := by
    convert hc.const_mul r using 1
    ring
  have hradD : HasDerivAt
      (fun x : ℝ => 1 - r ^ 2 * (Real.sin (x / 2)) ^ 2)
      (-(r ^ 2 * s * c)) a := by
    convert (hasDerivAt_const a (1 : ℝ)).sub ((hs.pow 2).const_mul (r ^ 2)) using 1
    simp only [s]
    ring
  have hqD : HasDerivAt
      (fun x : ℝ => Real.sqrt (1 - r ^ 2 * (Real.sin (x / 2)) ^ 2))
      (-(r ^ 2 * s * c) / (2 * q)) a := hradD.sqrt (ne_of_gt hrad)
  convert hnum.div hqD hqne using 1 <;>
    first | rfl | exact (second_algebra hqne hcircle hq2).symm

theorem arcSecond_nonpos {r a : ℝ}
    (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2)
    (ha0 : 0 ≤ a) (hapi : a ≤ Real.pi) :
    arcSecond r a ≤ 0 := by
  have hs0 : 0 ≤ Real.sin (a / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hrad : 0 ≤ 1 - r ^ 2 := by nlinarith [hr0, hrhalf]
  unfold arcSecond
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)

theorem arcAngle_concaveOn {r : ℝ}
    (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) Real.pi) (arcAngle r) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos
    (convex_Icc 0 Real.pi) (by fun_prop [arcAngle])
    (fun a _ => (hasDerivAt_arcAngle hr0 hrhalf a).hasDerivWithinAt)
    (fun a _ => (hasDerivAt_arcFirst hr0 hrhalf a).hasDerivWithinAt)
  intro a ha
  have ha' : 0 < a ∧ a < Real.pi := by simpa only [interior_Icc, Set.mem_Ioo] using ha
  exact arcSecond_nonpos hr0 hrhalf ha'.1.le ha'.2.le

def segment (u : ℝ) : ℝ := u - Real.sin u * Real.cos u

theorem hasDerivAt_segment (u : ℝ) :
    HasDerivAt segment (2 * (Real.sin u) ^ 2) u := by
  have h := (hasDerivAt_id u).sub ((Real.hasDerivAt_sin u).mul (Real.hasDerivAt_cos u))
  convert h using 1 <;>
    first | rfl | nlinarith [Real.sin_sq_add_cos_sq u]

/-- The negative boundary price preserves monotonicity on the entire real
line, so endpoint and degenerate-arc cases need no special argument. -/
theorem pricedSegment_monotone {mu : ℝ} (hmu : mu ≤ 0) :
    Monotone (fun u : ℝ => segment u - mu * u) := by
  have hd (u : ℝ) : HasDerivAt (fun x : ℝ => segment x - mu * x)
      (2 * (Real.sin u) ^ 2 - mu) u := by
    convert (hasDerivAt_segment u).sub ((hasDerivAt_id u).const_mul mu) using 1 <;> first | rfl | ring
  have hm : MonotoneOn (fun u : ℝ => segment u - mu * u) Set.univ := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_univ)
      (by fun_prop [segment]) (fun u _ => (hd u).hasDerivWithinAt)
    intro u _
    nlinarith [sq_nonneg (Real.sin u)]
  intro x y hxy
  exact hm (Set.mem_univ _) (Set.mem_univ _) hxy

end
end DiskCovering.Geometry.Wheel.WheelArcCalculus
