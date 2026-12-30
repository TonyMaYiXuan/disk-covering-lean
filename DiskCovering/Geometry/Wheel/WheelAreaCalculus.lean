module

public import DiskCovering.Geometry.Wheel.WheelScalarAlgebra
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

/-!

Continuous calculus bridge for the actual normalized curved-sector area.
The derivative formulas have proof bodies and the second-derivative sign is
connected to `ConcaveOn`; this is not a record carrying an assumed derivative.
The finite signed-area reduction is in `FiniteWheelArea`; extraction of the
actual Voronoi wheel is proved separately in the case-level classification modules.

Depends on `DiskCovering.Geometry.Wheel.WheelScalarAlgebra`.
-/

namespace DiskCovering.Geometry.Wheel.WheelAreaCalculus

open DiskCovering.Geometry.Wheel.WheelScalarAlgebra
noncomputable section

/-- Area of the curved sector with its apex at a small-disk center. -/
def curvedSector (r a : ℝ) : ℝ :=
  Real.arcsin (r * Real.sin (a / 2)) -
    (r * Real.sin (a / 2)) * Real.sqrt (1 - r ^ 2 * (Real.sin (a / 2)) ^ 2) +
    r ^ 2 * Real.sin a / 2

def sectorFirst (r a : ℝ) : ℝ :=
  r ^ 3 * ((Real.sin (a / 2)) ^ 2 * Real.cos (a / 2)) /
      Real.sqrt (1 - r ^ 2 * (Real.sin (a / 2)) ^ 2) +
    r ^ 2 * Real.cos a / 2

private theorem first_algebra {r s c q z : ℝ}
    (hq : q ≠ 0) (hq2 : q ^ 2 = 1 - r ^ 2 * s ^ 2) :
    (1 / q) * (r * c / 2) -
        ((r * c / 2) * q + (r * s) * (-(r ^ 2 * s * c) / (2 * q))) +
        r ^ 2 * z / 2 = r ^ 3 * (s ^ 2 * c) / q + r ^ 2 * z / 2 := by
  calc
    _ = (r * c * (1 - q ^ 2 + r ^ 2 * s ^ 2) + r ^ 2 * z * q) /
        (2 * q) := by field_simp [hq]; ring
    _ = _ := by rw [hq2]; field_simp [hq]; ring

private theorem second_algebra {r s c q : ℝ}
    (hq : q ≠ 0) (hq2 : q ^ 2 = 1 - r ^ 2 * s ^ 2) :
    ((r ^ 3 * (s * c ^ 2 - s ^ 3 / 2)) * q -
        (r ^ 3 * (s ^ 2 * c)) * (-(r ^ 2 * s * c) / (2 * q))) / q ^ 2 -
        r ^ 2 * s * c =
      -(r ^ 2 * s * curvatureBracket r s c q) / (2 * q ^ 3) := by
  calc
    _ = (r ^ 3 * s * (2 * c ^ 2 - s ^ 2) * q ^ 2 +
        r ^ 5 * s ^ 3 * c ^ 2 - 2 * r ^ 2 * s * c * q ^ 3) /
        (2 * q ^ 3) := by field_simp [hq]; ring
    _ = _ := by
      apply congrArg (fun x : ℝ => x / (2 * q ^ 3))
      rw [hq2]
      unfold curvatureBracket
      ring

/-- Actual first derivative, valid at every real angle in the common radius
range. In particular no endpoint differentiability premise is left open. -/
theorem hasDerivAt_curvedSector {r : ℝ}
    (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2) (a : ℝ) :
    HasDerivAt (curvedSector r) (sectorFirst r a) a := by
  let s := Real.sin (a / 2)
  let c := Real.cos (a / 2)
  let q := Real.sqrt (1 - r ^ 2 * s ^ 2)
  have hcircle : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  obtain ⟨hqpos, _, hq2⟩ := actual_root_bounds hr0 hrhalf hcircle
  have hqne : q ≠ 0 := ne_of_gt hqpos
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
  have hradD : HasDerivAt
      (fun x : ℝ => 1 - r ^ 2 * (Real.sin (x / 2)) ^ 2)
      (-(r ^ 2 * s * c)) a := by
    convert (hasDerivAt_const a (1 : ℝ)).sub ((hs.pow 2).const_mul (r ^ 2)) using 1
    simp only [s]
    ring
  have hqD : HasDerivAt
      (fun x : ℝ => Real.sqrt (1 - r ^ 2 * (Real.sin (x / 2)) ^ 2))
      (-(r ^ 2 * s * c) / (2 * q)) a := hradD.sqrt (ne_of_gt hrad)
  have hArc : HasDerivAt
      (fun x : ℝ => Real.arcsin (r * Real.sin (x / 2)))
      ((1 / q) * (r * c / 2)) a := by
    convert (Real.hasDerivAt_arcsin hm hp).comp a hinner using 1 <;>
      first | rfl | simp only [q, s, mul_pow]
  have hlast := ((Real.hasDerivAt_sin a).const_mul (r ^ 2)).div_const 2
  have hfull := (hArc.sub (hinner.mul hqD)).add hlast
  convert hfull using 1 <;>
    first
    | rfl
    | exact (first_algebra hqne hq2).symm

/-- Actual derivative of the actual first-derivative formula. -/
theorem hasDerivAt_sectorFirst {r : ℝ}
    (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2) (a : ℝ) :
    HasDerivAt (sectorFirst r) (sectorSecondFormula r a) a := by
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
  have hradD : HasDerivAt
      (fun x : ℝ => 1 - r ^ 2 * (Real.sin (x / 2)) ^ 2)
      (-(r ^ 2 * s * c)) a := by
    convert (hasDerivAt_const a (1 : ℝ)).sub ((hs.pow 2).const_mul (r ^ 2)) using 1
    simp only [s]
    ring
  have hqD : HasDerivAt
      (fun x : ℝ => Real.sqrt (1 - r ^ 2 * (Real.sin (x / 2)) ^ 2))
      (-(r ^ 2 * s * c) / (2 * q)) a := hradD.sqrt (ne_of_gt hrad)
  have hn : HasDerivAt
      (fun x : ℝ => r ^ 3 * ((Real.sin (x / 2)) ^ 2 * Real.cos (x / 2)))
      (r ^ 3 * (s * c ^ 2 - s ^ 3 / 2)) a := by
    convert ((hs.pow 2).mul hc).const_mul (r ^ 3) using 1
    simp only [s, c, Pi.pow_apply]
    ring
  have hsin : Real.sin a = 2 * s * c := by
    rw [show a = a / 2 + a / 2 by ring, Real.sin_add]
    dsimp [s, c]
    ring
  have hlast := ((Real.hasDerivAt_cos a).const_mul (r ^ 2)).div_const 2
  have hfull := (hn.div hqD hqne).add hlast
  convert hfull using 1 <;> try rfl
  dsimp [sectorSecondFormula]
  rw [hsin]
  convert (second_algebra hqne hq2).symm using 1
  ring

/-- The concavity needed by finite Jensen now refers to the actual area
function, and follows from its proved derivative formulas. -/
theorem curvedSector_concaveOn {r : ℝ}
    (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) Real.pi) (curvedSector r) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos
    (convex_Icc 0 Real.pi)
    (by fun_prop [curvedSector])
    (fun a _ => (hasDerivAt_curvedSector hr0 hrhalf a).hasDerivWithinAt)
    (fun a _ => (hasDerivAt_sectorFirst hr0 hrhalf a).hasDerivWithinAt)
  intro a ha
  have ha' : 0 < a ∧ a < Real.pi := by simpa only [interior_Icc, Set.mem_Ioo] using ha
  exact sectorSecondFormula_nonpos hr0 hrhalf ha'.1.le ha'.2.le

end
end DiskCovering.Geometry.Wheel.WheelAreaCalculus
