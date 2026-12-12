module

public import DiskCovering.Geometry.Circle.FixedChordLune

@[expose] public section

namespace DiskCovering.N30.Lower.B15
open Geometry.Rod (orient)
open Geometry.Basic (cross vadd vsmul vsub)

open Geometry.Wheel.WheelTriangleGeometry
open Geometry.Circle.FixedChordLune (center)

/-- The handoff q is on one side of the owner chord u,w and v is on the
other. The reflected handoff bounds v in the same physical coordinates
for every radius, including a non-saturated circumface. -/
theorem four_point_cap {u v w c q : Point} {r : ℝ}
    (hD : 0 < sqDist w u)
    (huq : sqDist u q = r^2) (hwq : sqDist w q = r^2)
    (huc : sqDist u c = sqDist w c) (hvc : sqDist u c = sqDist v c)
    (hr : sqDist u c ≤ r^2)
    (hv : 0 ≤ orient u v w) (hq : orient u q w ≤ 0) :
    sqDist v (u.1 + w.1 - q.1, u.2 + w.2 - q.2) ≤ r^2 := by
  obtain ⟨t,rfl⟩ := Geometry.Circle.FixedChordLune.circle_coefficient hD (huq.trans hwq.symm)
  obtain ⟨k,rfl⟩ := Geometry.Circle.FixedChordLune.circle_coefficient hD huc
  have hside : orient u (center u w t) w = -t * sqDist w u := by
    dsimp [orient, center, Geometry.Circle.FixedChordLune.midpoint, Geometry.Circle.CircleCenterBranch.midpoint,
      quarterTurn, vadd, vsub, vsmul, cross, sqDist]
    ring
  rw [hside] at hq
  have ht : 0 ≤ t := by
    by_contra! hn
    exact (not_lt_of_ge hq) (mul_pos (neg_pos.mpr hn) hD)
  have hd (a : ℝ) : sqDist u (center u w a) = (1/4+a^2)*sqDist w u :=
    (Geometry.Circle.CircleCenterBranch.offset_distance u w a).1
  have hkt : k^2 ≤ t^2 := by
    have hle : (1/4+k^2)*sqDist w u ≤ (1/4+t^2)*sqDist w u := by
      rw [← hd k, ← hd t, huq]
      exact hr
    linarith [(mul_le_mul_iff_left₀ hD).mp hle]
  have hlow : -t ≤ k := by
    by_contra! hn
    have hp := mul_pos (by linarith : 0 < -k-t) (by linarith : 0 < -k+t)
    nlinarith
  have hreflect : (u.1+w.1-(center u w t).1, u.2+w.2-(center u w t).2) =
      center u w (-t) := by
    apply Prod.ext <;> dsimp [center, Geometry.Circle.FixedChordLune.midpoint, Geometry.Circle.CircleCenterBranch.midpoint,
      quarterTurn, vadd, vsub, vsmul] <;> ring
  rw [hreflect]
  have hpow := Geometry.Circle.FixedChordLune.power_difference u v w (-t) k
  have hdiff : 2*(-t-k)*orient u v w ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hv
  have hdneg : sqDist u (center u w (-t)) = r^2 := by
    rw [hd, neg_sq, ← hd t, huq]
  linarith

end DiskCovering.N30.Lower.B15
