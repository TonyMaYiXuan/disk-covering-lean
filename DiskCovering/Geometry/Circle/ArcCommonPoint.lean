module

public import DiskCovering.Geometry.Wheel.WheelTriangleGeometry

@[expose] public section

/-! Support of the intersection of equal disks attached to circular arcs.
The projection inequality uses one physical center, both endpoints of its
actual circular arc, and the same common point. The radius is arbitrary
and nonnegative. -/

namespace DiskCovering.Geometry.Circle.ArcCommonPoint
open DiskCovering.Geometry.Basic (dot sqNorm)

open Wheel.WheelTriangleGeometry

noncomputable section

/-- Three circular directions, weighted by the sine of the opposite angle,
have zero vector sum.  The identity retains the actual point `q`. -/
theorem weighted_direction_identity (q : Point) (a b c : ℝ) :
    Real.sin (c-b) * dot q (Real.cos a, Real.sin a) +
    Real.sin (a-c) * dot q (Real.cos b, Real.sin b) +
    Real.sin (b-a) * dot q (Real.cos c, Real.sin c) = 0 := by
  simp only [dot, Real.sin_sub]
  ring

theorem common_point_projection
    {e c q : Point} {r a : ℝ} (he : sqNorm e = 1) (hr : 0 ≤ r)
    (hp : sqDist (arcPlus e a) c ≤ r^2)
    (hm : sqDist (arcMinus e a) c ≤ r^2)
    (hq : sqDist q c ≤ r^2) :
    Real.cos a - Real.sqrt (r^2-(Real.sin a)^2) - r ≤ dot q e := by
  let C := frame e c
  let Q := frame e q
  have hp' : (Real.cos a-C.1)^2+(Real.sin a-C.2)^2 ≤ r^2 := by
    rw [← frame_sqDist he, frame_arcPlus he] at hp
    simpa only [sqDist, C] using hp
  have hm' : (Real.cos a-C.1)^2+(-Real.sin a-C.2)^2 ≤ r^2 := by
    rw [← frame_sqDist he, frame_arcMinus he] at hm
    simpa only [sqDist, C] using hm
  have hq' : (Q.1-C.1)^2+(Q.2-C.2)^2 ≤ r^2 := by
    rw [← frame_sqDist he] at hq
    simpa only [sqDist, C, Q] using hq
  have hrad : 0 ≤ r^2-(Real.sin a)^2 := by
    nlinarith [sq_nonneg (C.1-Real.cos a), sq_nonneg C.2]
  have hsquare := Real.sq_sqrt hrad
  have hsqrt := Real.sqrt_nonneg (r^2-(Real.sin a)^2)
  have hc : Real.cos a-Real.sqrt (r^2-(Real.sin a)^2) ≤ C.1 := by
    nlinarith [sq_nonneg C.2]
  have hqcoord : C.1-r ≤ Q.1 := by
    nlinarith [sq_nonneg (Q.2-C.2)]
  change Real.cos a - Real.sqrt (r^2-(Real.sin a)^2) - r ≤ Q.1
  linarith

end
end DiskCovering.Geometry.Circle.ArcCommonPoint
