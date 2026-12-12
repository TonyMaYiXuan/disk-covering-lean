module

public import DiskCovering.Geometry.Circle.CircleCenterBranch
public import DiskCovering.Geometry.Rod.Triangulation

@[expose] public section

/-!
The unit-radius lune selected by an oriented actual chord.  A TRUE
equidistant circumcenter of radius at most one places the third vertex
inside the circle on its side of the chord and outside the other circle.
This does not follow from three independent rods to an arbitrary point.
-/

namespace DiskCovering.Geometry.Circle.FixedChordLune
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Basic (cross length length_sq sqNorm vadd vsmul vsub)

open Wheel.WheelTriangleGeometry
noncomputable section

def midpoint (u w : Point) : Point := DiskCovering.Geometry.Circle.CircleCenterBranch.midpoint u w
def offset (u w : Point) : ℝ := Real.sqrt (1 / sqDist w u - 1 / 4)
def center (u w : Point) (k : ℝ) : Point :=
  vadd (midpoint u w) (vsmul k (quarterTurn (vsub w u)))
def lower (u w : Point) : Point := center u w (-offset u w)
def upper (u w : Point) : Point := center u w (offset u w)

theorem upper_eq_opposite (u w : Point) :
    upper u w = (u.1 + w.1 - (lower u w).1, u.2 + w.2 - (lower u w).2) := by
  apply Prod.ext <;>
    dsimp [upper, lower, center, midpoint, DiskCovering.Geometry.Circle.CircleCenterBranch.midpoint, vadd, vsmul,
      quarterTurn, vsub] <;> ring

theorem offset_sq {u w : Point} (hD : 0 < sqDist w u) (hD4 : sqDist w u ≤ 4) :
    offset u w ^ 2 = 1 / sqDist w u - 1 / 4 := by
  apply Real.sq_sqrt
  have hh : (1 : ℝ) / 4 ≤ 1 / sqDist w u := by
    apply (le_div_iff₀ hD).mpr
    linarith
  linarith

theorem offset_identity {u w : Point} (hD : 0 < sqDist w u) (hD4 : sqDist w u ≤ 4) :
    (1 / 4 + offset u w ^ 2) * sqDist w u = 1 := by
  rw [offset_sq hD hD4]
  field_simp [hD.ne']; ring

theorem unit_endpoints {u w : Point} (hD : 0 < sqDist w u) (hD4 : sqDist w u ≤ 4) :
    sqDist u (lower u w) = 1 ∧ sqDist w (lower u w) = 1 ∧
    sqDist u (upper u w) = 1 ∧ sqDist w (upper u w) = 1 := by
  have hm := DiskCovering.Geometry.Circle.CircleCenterBranch.offset_distance u w (-offset u w)
  have hp := DiskCovering.Geometry.Circle.CircleCenterBranch.offset_distance u w (offset u w)
  have hi := offset_identity hD hD4
  have hboth := And.intro hm.1 (And.intro hm.2 (And.intro hp.1 hp.2))
  simpa only [lower, upper, center, midpoint, neg_sq, hi] using hboth

theorem circle_coefficient {u w c : Point} (hD : 0 < sqDist w u)
    (heq : sqDist u c = sqDist w c) :
    ∃ k : ℝ, c = center u w k := by
  let r := length (vsub u c)
  have hu : sqDist u c = r ^ 2 := (length_sq (vsub u c)).symm
  have hw : sqDist w c = r ^ 2 := heq.symm.trans hu
  have horth := (DiskCovering.Geometry.Circle.CircleCenterBranch.circle_offset hu hw).1
  have hrec := DiskCovering.Geometry.Circle.CircleCenterBranch.perpendicular_reconstruction horth
  let k := DiskCovering.Geometry.Circle.CircleCenterBranch.coefficient u w c / sqDist w u
  refine ⟨k, ?_⟩
  have hx := congrArg Prod.fst hrec
  have hy := congrArg Prod.snd hrec
  change sqDist w u * (c.1 - (midpoint u w).1) =
    DiskCovering.Geometry.Circle.CircleCenterBranch.coefficient u w c * (quarterTurn (vsub w u)).1 at hx
  change sqDist w u * (c.2 - (midpoint u w).2) =
    DiskCovering.Geometry.Circle.CircleCenterBranch.coefficient u w c * (quarterTurn (vsub w u)).2 at hy
  apply Prod.ext <;> dsimp [center, vadd, vsmul, k]
  · field_simp [hD.ne']
    nlinarith [hx]
  · field_simp [hD.ne']
    nlinarith [hy]

theorem power_difference (u v w : Point) (k t : ℝ) :
    (sqDist v (center u w k) - sqDist u (center u w k)) -
      (sqDist v (center u w t) - sqDist u (center u w t)) =
      2 * (k - t) * orient u v w := by
  dsimp [center, midpoint, DiskCovering.Geometry.Circle.CircleCenterBranch.midpoint, vadd, vsmul, quarterTurn,
    vsub, sqDist, orient, cross]
  ring

/-- The two unit-circle conclusions retain the real circumcenter's three
equal distances and its orientation.  A mere common disk is insufficient. -/
theorem lune {u v w c : Point} (hD : 0 < sqDist w u)
    (huv : sqDist u c = sqDist v c) (huw : sqDist u c = sqDist w c)
    (hcap : sqDist u c ≤ 1) (harea : 0 ≤ orient u v w) :
    sqDist u (lower u w) = 1 ∧ sqDist w (lower u w) = 1 ∧
      sqDist v (lower u w) ≤ 1 ∧ 1 ≤ sqDist v (upper u w) := by
  obtain ⟨k, hc⟩ := circle_coefficient hD huw
  have hk := (DiskCovering.Geometry.Circle.CircleCenterBranch.offset_distance u w k).1
  change sqDist u (center u w k) = (1 / 4 + k ^ 2) * sqDist w u at hk
  rw [hc, hk] at hcap
  have hnonneg : 0 ≤ k ^ 2 * sqDist w u := mul_nonneg (sq_nonneg k) hD.le
  have hD4 : sqDist w u ≤ 4 := by nlinarith
  have hp := offset_identity hD hD4
  have hksq : k ^ 2 ≤ offset u w ^ 2 := by
    apply (mul_le_mul_iff_left₀ hD).mp
    nlinarith
  have hp0 : 0 ≤ offset u w := Real.sqrt_nonneg _
  have hkl : -offset u w ≤ k := by nlinarith
  have hku : k ≤ offset u w := by nlinarith
  have hzero : sqDist v (center u w k) - sqDist u (center u w k) = 0 := by
    rw [← hc]
    linarith
  have hm := power_difference u v w (-offset u w) k
  have hplus := power_difference u v w (offset u w) k
  have he := unit_endpoints hD hD4
  have hmn : 2 * (-offset u w - k) * orient u v w ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) harea
  have hpn : 0 ≤ 2 * (offset u w - k) * orient u v w :=
    mul_nonneg (by linarith) harea
  change sqDist v (lower u w) - sqDist u (lower u w) - _ = _ at hm
  change sqDist v (upper u w) - sqDist u (upper u w) - _ = _ at hplus
  rw [hzero, he.1] at hm
  rw [hzero, he.2.2.1] at hplus
  exact ⟨he.1, he.2.1, by linarith, by linarith⟩

theorem lower_coordinates (r s θ : ℝ) :
    (lower (r, 0) (s * Real.cos θ, s * Real.sin θ)).1 =
      (r + s * Real.cos θ) / 2 + offset (r, 0) (s * Real.cos θ, s * Real.sin θ) *
        s * Real.sin θ ∧
    (lower (r, 0) (s * Real.cos θ, s * Real.sin θ)).2 =
      s * Real.sin θ / 2 - offset (r, 0) (s * Real.cos θ, s * Real.sin θ) *
        (s * Real.cos θ - r) := by
  constructor <;> dsimp [lower, center, midpoint, DiskCovering.Geometry.Circle.CircleCenterBranch.midpoint,
    vadd, vsmul, quarterTurn, vsub] <;> ring

/-- This signed sine identity is used unchanged on both sides of the
half-turn seam; replacing the sine by its absolute value would be wrong. -/
theorem lower_norm (r s θ : ℝ)
    (hD : 0 < sqDist (s * Real.cos θ, s * Real.sin θ) (r, 0))
    (hD4 : sqDist (s * Real.cos θ, s * Real.sin θ) (r, 0) ≤ 4) :
    sqNorm (lower (r, 0) (s * Real.cos θ, s * Real.sin θ)) =
      1 + r * s * Real.cos θ + 2 * r * s * Real.sin θ *
        offset (r, 0) (s * Real.cos θ, s * Real.sin θ) := by
  let z := lower (r, 0) (s * Real.cos θ, s * Real.sin θ)
  have hu : sqDist (r, 0) z = 1 := (unit_endpoints hD hD4).1
  have hz := (lower_coordinates r s θ).1
  change z.1 = _ at hz
  have hid : sqNorm z = sqDist (r, 0) z - r ^ 2 + 2 * r * z.1 := by
    dsimp [sqNorm, sqDist]
    ring
  change sqNorm z = _
  rw [hid, hu, hz]
  ring

end
end DiskCovering.Geometry.Circle.FixedChordLune
