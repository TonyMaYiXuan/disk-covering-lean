module

public import DiskCovering.Geometry.Basic.Planar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
Generic real-plane distance semantics for the small-disk
obstruction. Polar coordinates are tied to the actual points by equalities.
An angle may be any real lift with the correct cosine; no cyclic ordering of
the points or equality of their radial distances is assumed.
-/

namespace DiskCovering.Geometry.Wheel.PolarChordDistance
open DiskCovering.Geometry.Basic (dot sqDist_eq sqNorm)
noncomputable section

def polarPoint (R t : ℝ) : Point := (R * Real.cos t, R * Real.sin t)

theorem sqNorm_polarPoint (R t : ℝ) : sqNorm (polarPoint R t) = R ^ 2 := by
  calc
    _ = R ^ 2 * ((Real.cos t) ^ 2 + (Real.sin t) ^ 2) := by
      unfold sqNorm polarPoint
      ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq]; ring

theorem dot_polarPoint (R S u v : ℝ) :
    dot (polarPoint R u) (polarPoint S v) = R * S * Real.cos (v - u) := by
  unfold dot polarPoint
  rw [Real.cos_sub]
  ring

/-- The exact half-angle identity separates the radial sum and difference. -/
theorem sqDist_polar_halfangle {p q : Point} {R S u v eta : ℝ}
    (hp : p = polarPoint R u) (hq : q = polarPoint S v)
    (hcos : Real.cos eta = Real.cos (v - u)) :
    sqDist p q = (R + S) ^ 2 * (Real.sin (eta / 2)) ^ 2 +
      (R - S) ^ 2 * (Real.cos (eta / 2)) ^ 2 := by
  rw [hp, hq, sqDist_eq, sqNorm_polarPoint, sqNorm_polarPoint, dot_polarPoint, ← hcos]
  have hc : Real.cos eta =
      (Real.cos (eta / 2)) ^ 2 - (Real.sin (eta / 2)) ^ 2 := by
    have hd := Real.cos_two_mul (eta / 2)
    rw [show 2 * (eta / 2) = eta by ring] at hd
    nlinarith [hd, Real.sin_sq_add_cos_sq (eta / 2)]
  rw [hc]
  have hcirc := congrArg (fun z : ℝ => (R ^ 2 + S ^ 2) * z)
    (Real.sin_sq_add_cos_sq (eta / 2))
  nlinarith [hcirc]

/-- On [v,2*pi-v], the sine of the half-angle is minimized at either end.
The second half is handled by reflection, so this includes obtuse and
over-pi lifted angles. -/
theorem sin_half_lower {v eta : ℝ}
    (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi)
    (heta : v ≤ eta ∧ eta ≤ 2 * Real.pi - v) :
    Real.sin (v / 2) ≤ Real.sin (eta / 2) := by
  have hv : v / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith⟩
  by_cases he : eta ≤ Real.pi
  · have he' : eta / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [heta.1, Real.pi_pos], by linarith⟩
    exact Real.monotoneOn_sin hv he' (by linarith [heta.1])
  · have he' : (2 * Real.pi - eta) / 2 ∈
        Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [heta.2, Real.pi_pos], by linarith⟩
    have h := Real.monotoneOn_sin hv he' (by linarith [heta.2] :
      v / 2 ≤ (2 * Real.pi - eta) / 2)
    simpa only [show (2 * Real.pi - eta) / 2 = Real.pi - eta / 2 by ring,
      Real.sin_pi_sub] using h

/-- From actual polar data, a radial-sum lower bound and an angular range,
derive a strict squared-distance obstruction. The only scalar margin is
independent of the points and is instantiated by the case's exact certificate. -/
theorem sqDist_gt_of_radial_sum {p q : Point} {R S u v eta angleMin H r : ℝ}
    (hp : p = polarPoint R u) (hq : q = polarPoint S v)
    (hcos : Real.cos eta = Real.cos (v - u))
    (hr0 : 0 ≤ r) (hH0 : 0 ≤ H)
    (hsum : 2 * H ≤ R + S)
    (hangle0 : 0 ≤ angleMin) (hanglepi : angleMin ≤ Real.pi)
    (heta : angleMin ≤ eta ∧ eta ≤ 2 * Real.pi - angleMin)
    (hmargin : 2 * r < 2 * H * Real.sin (angleMin / 2)) :
    4 * r ^ 2 < sqDist p q := by
  have hs0 : 0 ≤ Real.sin (angleMin / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hs := sin_half_lower hangle0 hanglepi heta
  have hsum0 : 0 ≤ R + S := by linarith
  have hmul : 2 * H * Real.sin (angleMin / 2) ≤
      (R + S) * Real.sin (eta / 2) := mul_le_mul hsum hs hs0 hsum0
  have hprod : 2 * r < (R + S) * Real.sin (eta / 2) := hmargin.trans_le hmul
  have hprod0 : 0 < (R + S) * Real.sin (eta / 2) := by linarith
  have hsq : 4 * r ^ 2 < ((R + S) * Real.sin (eta / 2)) ^ 2 := by
    have hpositive := mul_pos (sub_pos.mpr hprod)
      (show 0 < (R + S) * Real.sin (eta / 2) + 2 * r by linarith)
    nlinarith [hpositive]
  rw [sqDist_polar_halfangle hp hq hcos]
  have hrest := mul_nonneg (sq_nonneg (R - S)) (sq_nonneg (Real.cos (eta / 2)))
  nlinarith [hsq, hrest]

end
end DiskCovering.Geometry.Wheel.PolarChordDistance
