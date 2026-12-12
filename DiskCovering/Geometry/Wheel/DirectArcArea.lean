module

public import DiskCovering.Geometry.Basic.Planar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

/-!

The actual-boundary-halfarc envelope
  G_r(u) = u - sin(u)cos(u) + sin(u)sqrt(r^2-sin(u)^2).
Its geometric bound uses only the two actual endpoint covering distances.
It does not compare a boundary arc to an angle measured at a displaced center.

The geometric bound, first/second derivatives and concavity have proof bodies.
The polygonal/Voronoi decomposition of a whole covering is a separate obligation.
-/

namespace DiskCovering.Geometry.Wheel.DirectArcArea
open scoped BigOperators
noncomputable section

/-- Oriented area bounded by an arc with endpoints (cos u, +- sin u)
and the two segments from an apex p to its endpoints. -/
def arcContribution (u : ℝ) (p : Point) : ℝ := u - Real.sin u * p.1

def arcArea (r u : ℝ) : ℝ :=
  u - Real.sin u * Real.cos u +
    Real.sin u * Real.sqrt (r ^ 2 - (Real.sin u) ^ 2)

/-- Simultaneous containment of two chord endpoints controls the entire
normal height. No symmetry or same-side assumption on p is used. -/
theorem chord_height_le {r s c : ℝ} {p : Point}
    (hp : sqDist (c, s) p ≤ r ^ 2)
    (hm : sqDist (c, -s) p ≤ r ^ 2) :
    c - p.1 ≤ Real.sqrt (r ^ 2 - s ^ 2) := by
  have hheight : (c - p.1) ^ 2 ≤ r ^ 2 - s ^ 2 := by
    dsimp [sqDist] at hp hm
    nlinarith [sq_nonneg p.2]
  have hrad : 0 ≤ r ^ 2 - s ^ 2 :=
    (sq_nonneg (c - p.1)).trans hheight
  have hsq := Real.sq_sqrt hrad
  have hq := Real.sqrt_nonneg (r ^ 2 - s ^ 2)
  by_contra! hbad
  nlinarith [hheight, hsq, hq]

/-- The geometric envelope is connected to the actual squared-distance
predicate used by the original disk-covering problem. -/
theorem arcContribution_le {r u : ℝ} {p : Point}
    (hs : 0 ≤ Real.sin u)
    (hp : sqDist (Real.cos u, Real.sin u) p ≤ r ^ 2)
    (hm : sqDist (Real.cos u, -Real.sin u) p ≤ r ^ 2) :
    arcContribution u p ≤ arcArea r u := by
  have hheight := chord_height_le hp hm
  have hscaled := mul_le_mul_of_nonneg_left hheight hs
  unfold arcContribution arcArea
  nlinarith [hscaled]

def arcAreaFirst (r u : ℝ) : ℝ :=
  2 * (Real.sin u) ^ 2 +
    Real.cos u * Real.sqrt (r ^ 2 - (Real.sin u) ^ 2) -
    (Real.sin u) ^ 2 * Real.cos u / Real.sqrt (r ^ 2 - (Real.sin u) ^ 2)

def secondBracket (s c w : ℝ) : ℝ :=
  4 * c * w ^ 3 - w ^ 4 - (3 - 4 * s ^ 2) * w ^ 2 - c ^ 2 * s ^ 2

def arcAreaSecond (r u : ℝ) : ℝ :=
  let s := Real.sin u
  let c := Real.cos u
  let w := Real.sqrt (r ^ 2 - s ^ 2)
  s / w ^ 3 * secondBracket s c w

/-- The concavity sign reduces to this small real-polynomial inequality. -/
theorem secondBracket_nonpos {r s c w : ℝ}
    (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2)
    (hc1 : c ≤ 1) (hw0 : 0 ≤ w) (hw2 : w ^ 2 = r ^ 2 - s ^ 2) :
    secondBracket s c w ≤ 0 := by
  have hr2 : r ^ 2 ≤ 1 / 4 := by nlinarith [hr0, hrhalf]
  have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith [hw2, sq_nonneg w]
  have hwr : w ≤ r := by nlinarith [hw2, sq_nonneg s, hw0, hr0]
  have hcw : c * w ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_right hc1 hw0
    nlinarith [h, hwr, hrhalf]
  have hgap : 4 * c * w ≤ 3 - 4 * s ^ 2 := by nlinarith [hcw, hs2]
  have hproduct := mul_le_mul_of_nonneg_right hgap (sq_nonneg w)
  have hlast : 0 ≤ c ^ 2 * s ^ 2 := mul_nonneg (sq_nonneg c) (sq_nonneg s)
  have hfour : 0 ≤ w ^ 4 := by positivity
  unfold secondBracket
  nlinarith [hproduct, hlast, hfour]

private theorem first_algebra {s c w : ℝ} (hcircle : s ^ 2 + c ^ 2 = 1) :
    1 - (c * c + s * (-s)) + (c * w + s * (-(s * c) / w)) =
      2 * s ^ 2 + c * w - s ^ 2 * c / w := by
  have hid : 1 - c ^ 2 + s ^ 2 = 2 * s ^ 2 := by linarith [hcircle]
  calc
    _ = (1 - c ^ 2 + s ^ 2) + c * w - s ^ 2 * c / w := by ring
    _ = _ := by rw [hid]

private theorem second_algebra {s c w : ℝ}
    (hw : w ≠ 0) (hcircle : s ^ 2 + c ^ 2 = 1) :
    4 * s * c + (-s * w + c * (-(s * c) / w)) -
      (((2 * s * c) * c + s ^ 2 * (-s)) * w -
        (s ^ 2 * c) * (-(s * c) / w)) / w ^ 2 =
      s / w ^ 3 * secondBracket s c w := by
  have hid : -3 * c ^ 2 + s ^ 2 = -(3 - 4 * s ^ 2) := by linarith [hcircle]
  calc
    _ = s * (4 * c * w ^ 3 - w ^ 4 +
        (-3 * c ^ 2 + s ^ 2) * w ^ 2 - c ^ 2 * s ^ 2) / w ^ 3 := by
      field_simp [hw]
      ring
    _ = _ := by rw [hid]; unfold secondBracket; ring

theorem hasDerivAt_arcArea {r u : ℝ}
    (hrad : (Real.sin u) ^ 2 < r ^ 2) :
    HasDerivAt (arcArea r) (arcAreaFirst r u) u := by
  let s := Real.sin u
  let c := Real.cos u
  let w := Real.sqrt (r ^ 2 - s ^ 2)
  have hwpos : 0 < w := Real.sqrt_pos.2 (sub_pos.mpr hrad)
  have hwne : w ≠ 0 := ne_of_gt hwpos
  have hs := Real.hasDerivAt_sin u
  have hc := Real.hasDerivAt_cos u
  have hradD : HasDerivAt (fun x : ℝ => r ^ 2 - (Real.sin x) ^ 2)
      (-2 * s * c) u := by
    convert (hasDerivAt_const u (r ^ 2)).sub (hs.pow 2) using 1
    simp only [s, c]
    ring
  have hwD : HasDerivAt
      (fun x : ℝ => Real.sqrt (r ^ 2 - (Real.sin x) ^ 2))
      (-(s * c) / w) u := by
    convert hradD.sqrt (ne_of_gt (sub_pos.mpr hrad)) using 1
    dsimp [w]
    ring
  have hfull := ((hasDerivAt_id u).sub (hs.mul hc)).add (hs.mul hwD)
  convert hfull using 1 <;>
    first
    | rfl
    | exact (first_algebra (Real.sin_sq_add_cos_sq u)).symm

theorem hasDerivAt_arcAreaFirst {r u : ℝ}
    (hrad : (Real.sin u) ^ 2 < r ^ 2) :
    HasDerivAt (arcAreaFirst r) (arcAreaSecond r u) u := by
  let s := Real.sin u
  let c := Real.cos u
  let w := Real.sqrt (r ^ 2 - s ^ 2)
  have hwpos : 0 < w := Real.sqrt_pos.2 (sub_pos.mpr hrad)
  have hwne : w ≠ 0 := ne_of_gt hwpos
  have hs := Real.hasDerivAt_sin u
  have hc := Real.hasDerivAt_cos u
  have hradD : HasDerivAt (fun x : ℝ => r ^ 2 - (Real.sin x) ^ 2)
      (-2 * s * c) u := by
    convert (hasDerivAt_const u (r ^ 2)).sub (hs.pow 2) using 1
    simp only [s, c]
    ring
  have hwD : HasDerivAt
      (fun x : ℝ => Real.sqrt (r ^ 2 - (Real.sin x) ^ 2))
      (-(s * c) / w) u := by
    convert hradD.sqrt (ne_of_gt (sub_pos.mpr hrad)) using 1
    dsimp [w]
    ring
  have hfirst := (hs.pow 2).const_mul 2
  have hsecond := hc.mul hwD
  have hthird := ((hs.pow 2).mul hc).div hwD hwne
  have hfull := (hfirst.add hsecond).sub hthird
  convert hfull using 1 <;> try rfl
  dsimp [arcAreaSecond]
  convert (second_algebra hwne (Real.sin_sq_add_cos_sq u)).symm using 1
  ring

theorem arcAreaSecond_nonpos {r u : ℝ}
    (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2)
    (hs0 : 0 ≤ Real.sin u) (hrad : (Real.sin u) ^ 2 < r ^ 2) :
    arcAreaSecond r u ≤ 0 := by
  let s := Real.sin u
  let c := Real.cos u
  let w := Real.sqrt (r ^ 2 - s ^ 2)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw2 : w ^ 2 = r ^ 2 - s ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hrad.le)
  have hB := secondBracket_nonpos hr0 hrhalf (Real.cos_le_one u) hw0 hw2
  change s / w ^ 3 * secondBracket s c w ≤ 0
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hs0 (pow_nonneg hw0 3)) hB

private theorem interior_arc_bounds {r u : ℝ}
    (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2)
    (hu : u ∈ interior (Set.Icc (0 : ℝ) (Real.arcsin r))) :
    0 ≤ Real.sin u ∧ (Real.sin u) ^ 2 < r ^ 2 := by
  have hu' : 0 < u ∧ u < Real.arcsin r := by simpa only [interior_Icc, Set.mem_Ioo] using hu
  have hb := Real.arcsin_le_pi_div_two r
  have hs0 : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu'.1.le
    (by linarith [Real.pi_pos])
  have hslt : Real.sin u < r := by
    have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ u) hb hu'.2
    simpa only [Real.sin_arcsin (by linarith : -1 ≤ r) (by linarith : r ≤ 1)] using h
  exact ⟨hs0, by nlinarith [hslt, hs0, hr0]⟩

/-- Full closed-interval concavity, including the zero-square-root endpoint
by continuity. Derivatives are used only on the open interior. -/
theorem arcArea_concaveOn {r : ℝ} (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) (Real.arcsin r)) (arcArea r) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos
    (convex_Icc 0 (Real.arcsin r))
    (by fun_prop [arcArea])
    (fun u hu => (hasDerivAt_arcArea (interior_arc_bounds hr0 hrhalf hu).2).hasDerivWithinAt)
    (fun u hu => (hasDerivAt_arcAreaFirst (interior_arc_bounds hr0 hrhalf hu).2).hasDerivWithinAt)
  intro u hu
  obtain ⟨hs0, hrad⟩ := interior_arc_bounds hr0 hrhalf hu
  exact arcAreaSecond_nonpos hr0 hrhalf hs0 hrad

/-- A genuine tangent bound on the full closed geometric domain. The base
point is interior, so the square-root derivative has a nonzero denominator. -/
theorem arcArea_le_tangent {r a u : ℝ}
    (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2)
    (ha : a ∈ Set.Ioo (0 : ℝ) (Real.arcsin r))
    (hu : u ∈ Set.Icc (0 : ℝ) (Real.arcsin r)) :
    arcArea r u ≤ arcArea r a + arcAreaFirst r a * (u - a) := by
  have haClosed : a ∈ Set.Icc (0 : ℝ) (Real.arcsin r) := ⟨ha.1.le, ha.2.le⟩
  have hrad := (interior_arc_bounds hr0 hrhalf
    (by simpa only [interior_Icc] using ha)).2
  have hderiv := hasDerivAt_arcArea hrad
  have hconc := arcArea_concaveOn hr0 hrhalf
  by_cases hright : a < u
  · have hs := hconc.slope_le_of_hasDerivAt haClosed hu hright hderiv
    rw [slope_def_field] at hs
    have hnum := (div_le_iff₀ (sub_pos.mpr hright)).mp hs
    linarith
  · by_cases hleft : u < a
    · have hs := hconc.le_slope_of_hasDerivAt hu haClosed hleft hderiv
      rw [slope_def_field] at hs
      have hnum := (le_div_iff₀ (sub_pos.mpr hleft)).mp hs
      nlinarith
    · have heq : u = a := le_antisymm (le_of_not_gt hright) (le_of_not_gt hleft)
      rw [heq]
      simp

/-- A positive-slope tangent takes its largest value at the right endpoint.
This supplies a global bound from one scalar tangent certificate. -/
theorem arcArea_le_of_positive_tangent_endpoint {r a B u : ℝ}
    (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2)
    (ha : a ∈ Set.Ioo (0 : ℝ) (Real.arcsin r))
    (hslope : 0 ≤ arcAreaFirst r a)
    (hcap : arcArea r a + arcAreaFirst r a * (Real.arcsin r - a) ≤ B)
    (hu : u ∈ Set.Icc (0 : ℝ) (Real.arcsin r)) : arcArea r u ≤ B := by
  have ht := arcArea_le_tangent hr0 hrhalf ha hu
  have hm := mul_le_mul_of_nonneg_left
    (sub_le_sub_right hu.2 a) hslope
  linarith

/-- Finite Jensen reduction expressed by one tangent. Its sign is crucial:
when the derivative is nonpositive, a lower bound on the total angle suffices. -/
theorem sum_arcArea_le_of_budget {k : ℕ} (u : Fin k → ℝ) {r a : ℝ}
    (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2)
    (ha : a ∈ Set.Ioo (0 : ℝ) (Real.arcsin r))
    (hslope : arcAreaFirst r a ≤ 0)
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) (Real.arcsin r))
    (hbudget : (k : ℝ) * a ≤ ∑ i, u i) :
    (∑ i, arcArea r (u i)) ≤ (k : ℝ) * arcArea r a := by
  have hsum : (∑ i, arcArea r (u i)) ≤ (k : ℝ) * arcArea r a +
      arcAreaFirst r a * ((∑ i, u i) - (k : ℝ) * a) := by
    calc
      _ ≤ ∑ i, (arcArea r a + arcAreaFirst r a * (u i - a)) :=
        Finset.sum_le_sum (fun i _ => arcArea_le_tangent hr0 hrhalf ha (hu i))
      _ = _ := by
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub,
          ← Finset.mul_sum]
        ring
  have hprice := mul_nonpos_of_nonpos_of_nonneg hslope (sub_nonneg.mpr hbudget)
  linarith

end
end DiskCovering.Geometry.Wheel.DirectArcArea
