module

public import DiskCovering.Geometry.Circle.WeightedCircularCaps
public import DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking
public import DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-! Positive second-harmonic mass on a translated unit circle.

The primitive supplies both its exact full-circle mass and exact cap mass.
The finite-cover theorem therefore follows from actual covered points,
without assigning independent eccentricities to different circles. -/
namespace DiskCovering.Geometry.Circle.HarmonicCircleMass
open DiskCovering.Geometry.Basic (cross dot length length_sq sqNorm vsub)
open Wheel.RelativeBoundaryAngle Wheel.PolarChordDistance
open scoped BigOperators
noncomputable section

def primitive (b c : ℝ) (X : Point) (θ : ℝ) : ℝ :=
  θ + b * X.1 * Real.sin θ - b * X.2 * Real.cos θ +
    c / 2 * (X.1 ^ 2 - X.2 ^ 2) * Real.sin (2 * θ) -
    c * X.1 * X.2 * Real.cos (2 * θ)

def density (b c : ℝ) (X : Point) (θ : ℝ) : ℝ :=
  1 + b * (X.1 * Real.cos θ + X.2 * Real.sin θ) +
    c * ((X.1 ^ 2 - X.2 ^ 2) * Real.cos (2 * θ) +
      2 * X.1 * X.2 * Real.sin (2 * θ))

theorem primitive_hasDeriv (b c : ℝ) (X : Point) (θ : ℝ) :
    HasDerivAt (primitive b c X) (density b c X θ) θ := by
  have htwo : HasDerivAt (fun x : ℝ => 2 * x) 2 θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
  have h := ((((hasDerivAt_id θ).add
    ((Real.hasDerivAt_sin θ).const_mul (b * X.1))).sub
      ((Real.hasDerivAt_cos θ).const_mul (b * X.2))).add
        (htwo.sin.const_mul (c / 2 * (X.1 ^ 2 - X.2 ^ 2)))).sub
          (htwo.cos.const_mul (c * X.1 * X.2))
  exact h.congr_deriv (by unfold density; ring)

theorem density_eq_quadratic (b c : ℝ) (X : Point) (θ : ℝ) :
    density b c X θ = 1 + b * dot X (unitPoint θ) +
      c * (2 * (dot X (unitPoint θ)) ^ 2 - sqNorm X) := by
  have hx := congrArg (fun v : ℝ => c * X.2 ^ 2 * v) (Real.sin_sq_add_cos_sq θ)
  simp only [density, dot, sqNorm, unitPoint, polarPoint, one_mul,
    Real.cos_two_mul, Real.sin_two_mul]
  nlinarith only [hx]

def minimumPoint (b c h : ℝ) : ℝ := max (-h) (min h (-b / (4 * c)))
def densityMinimum (b c h : ℝ) : ℝ :=
  1 - c * h ^ 2 + b * minimumPoint b c h + 2 * c * (minimumPoint b c h) ^ 2

theorem quadratic_minimum {b c h x : ℝ} (hc : 0 < c) (hh : 0 ≤ h)
    (hx : x ∈ Set.Icc (-h) h) :
    b * minimumPoint b c h + 2 * c * (minimumPoint b c h) ^ 2 ≤
      b * x + 2 * c * x ^ 2 := by
  let z := -b / (4 * c)
  have hb : b = -4 * c * z := by dsimp [z]; field_simp [hc.ne']
  by_cases hzlo : z ≤ -h
  · have hm : minimumPoint b c h = -h := by
      unfold minimumPoint
      change max (-h) (min h z) = -h
      rw [min_eq_right (by linarith), max_eq_left hzlo]
    rw [hm, hb]
    have hp := mul_nonneg
      (mul_nonneg (show 0 ≤ 2 * c by positivity) (show 0 ≤ x + h by linarith [hx.1]))
      (show 0 ≤ x - h - 2 * z by linarith [hx.1])
    nlinarith only [hp]
  · by_cases hzhi : h ≤ z
    · have hm : minimumPoint b c h = h := by
        unfold minimumPoint
        change max (-h) (min h z) = h
        rw [min_eq_left hzhi, max_eq_right (by linarith)]
      rw [hm, hb]
      have hp := mul_nonneg
        (mul_nonneg (show 0 ≤ 2 * c by positivity) (show 0 ≤ h - x by linarith [hx.2]))
        (show 0 ≤ 2 * z - h - x by linarith [hx.2])
      nlinarith only [hp]
    · have hm : minimumPoint b c h = z := by
        unfold minimumPoint
        change max (-h) (min h z) = z
        rw [min_eq_right (le_of_not_ge hzhi), max_eq_right (le_of_not_ge hzlo)]
      rw [hm, hb]
      have hp := mul_nonneg (show 0 ≤ 2 * c by positivity) (sq_nonneg (x - z))
      nlinarith only [hp]

theorem projection_mem {X : Point} {h θ : ℝ} (hh : 0 ≤ h)
    (hX : sqNorm X ≤ h ^ 2) : dot X (unitPoint θ) ∈ Set.Icc (-h) h := by
  have hgram := Wheel.WheelTriangleGeometry.cross_sq_add_dot_sq X (unitPoint θ)
  rw [unitPoint_sqNorm, mul_one] at hgram
  constructor <;> nlinarith [sq_nonneg (cross X (unitPoint θ))]

theorem density_ge_minimum {b c h : ℝ} {X : Point} (hc : 0 < c) (hh : 0 ≤ h)
    (hX : sqNorm X ≤ h ^ 2) (θ : ℝ) :
    densityMinimum b c h ≤ density b c X θ := by
  have hm := quadratic_minimum (b := b) hc hh (projection_mem hh hX (θ := θ))
  have hx := mul_le_mul_of_nonneg_left hX hc.le
  rw [density_eq_quadratic]
  dsimp [densityMinimum]
  linarith

theorem primitive_monotone {b c h : ℝ} {X : Point}
    (hc : 0 < c) (hh : 0 ≤ h) (hX : sqNorm X ≤ h ^ 2)
    (hpositive : 0 ≤ densityMinimum b c h) : Monotone (primitive b c X) :=
  monotone_of_hasDerivAt_nonneg (primitive_hasDeriv b c X)
    (fun θ => hpositive.trans (density_ge_minimum hc hh hX θ))

theorem primitive_period (b c : ℝ) (X : Point) (θ : ℝ) :
    primitive b c X (θ + 2 * Real.pi) = primitive b c X θ + 2 * Real.pi := by
  have htwo : 2 * (θ + 2 * Real.pi) = 2 * θ + (2 : ℤ) * (2 * Real.pi) := by
    norm_num
    ring
  simp only [primitive, htwo, Real.sin_add_two_pi, Real.cos_add_two_pi,
    Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  ring

def capMass (b c t s y : ℝ) : ℝ :=
  Real.arccos (s / 2) + Real.sqrt (1 - s ^ 2 / 4) *
    (b * ((t ^ 2 - s ^ 2 - y) / (2 * s)) +
      c * s * (((t ^ 2 - s ^ 2 - y) / (2 * s)) ^ 2 - y / 2))

theorem capMass_zero {b c t s y : ℝ} (hs : 2 ≤ s) : capMass b c t s y = 0 := by
  have hsquare : 1 - s ^ 2 / 4 ≤ 0 := by nlinarith
  simp only [capMass, Real.arccos_of_one_le (by linarith : 1 ≤ s / 2),
    Real.sqrt_eq_zero_of_nonpos hsquare, zero_mul, add_zero]

/-- The half mass of a cap of half angle `a`, before binding its center to
the actual disk. -/
theorem halfMass_formula (b c : ℝ) (X : Point) (φ a : ℝ) :
    (primitive b c X (φ + a) - primitive b c X (φ - a)) / 2 =
      a + b * Real.sin a * dot X (unitPoint φ) +
        c / 2 * Real.sin (2 * a) * (2 * (dot X (unitPoint φ)) ^ 2 - sqNorm X) := by
  have hplus : 2 * (φ + a) = 2 * φ + 2 * a := by ring
  have hminus : 2 * (φ - a) = 2 * φ - 2 * a := by ring
  have hcircle := congrArg (fun v : ℝ => c * X.2 ^ 2 * Real.sin (2 * a) * v)
    (Real.sin_sq_add_cos_sq φ)
  simp only [primitive, hplus, hminus, Real.sin_add, Real.sin_sub,
    Real.cos_add, Real.cos_sub, dot, unitPoint, polarPoint, one_mul, sqNorm,
    Real.cos_two_mul, Real.sin_two_mul] at *
  nlinarith only [hcircle]

theorem capMass_eq_halfMass {b c : ℝ} {X S : Point} {φ : ℝ}
    (hs : 0 < length (vsub S X))
    (hrep : vsub S X = polarPoint (length (vsub S X)) φ)
    (hs2 : length (vsub S X) ≤ 2) :
    capMass b c (length S) (length (vsub S X)) (sqNorm X) =
      (primitive b c X (φ + Real.arccos (length (vsub S X) / 2)) -
        primitive b c X (φ - Real.arccos (length (vsub S X) / 2))) / 2 := by
  let s := length (vsub S X)
  have hs0 : 0 < s := hs
  have hcos := Real.cos_arccos (show -1 ≤ s / 2 by linarith) (show s / 2 ≤ 1 by linarith)
  have hsin : Real.sin (Real.arccos (s / 2)) = Real.sqrt (1 - s ^ 2 / 4) := by
    rw [Real.sin_arccos]
    congr 1
    ring
  have hdot : dot X (vsub S X) = s * dot X (unitPoint φ) := by
    rw [hrep]
    dsimp [dot, unitPoint, polarPoint, s]
    ring
  have hgeom : (length S) ^ 2 - s ^ 2 - sqNorm X = 2 * dot X (vsub S X) := by
    dsimp [s]
    rw [length_sq, length_sq]
    dsimp [sqNorm, dot, vsub]
    ring
  have hprojection : ((length S) ^ 2 - s ^ 2 - sqNorm X) / (2 * s) =
      dot X (unitPoint φ) := by
    rw [hgeom, hdot]
    field_simp [hs0.ne']
  change capMass b c (length S) s (sqNorm X) =
    (primitive b c X (φ + Real.arccos (s / 2)) -
      primitive b c X (φ - Real.arccos (s / 2))) / 2
  rw [halfMass_formula]
  simp only [capMass, hprojection, Real.sin_two_mul, hsin, hcos]
  ring

end
end DiskCovering.Geometry.Circle.HarmonicCircleMass
