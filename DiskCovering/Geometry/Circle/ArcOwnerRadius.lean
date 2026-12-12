module

public import DiskCovering.Geometry.Circle.ArcCommonPoint
public import DiskCovering.Geometry.UnitDiskVoronoi.Circle

@[expose] public section

/-!
The radial lower bound of a physical owner of a closed circular arc.
Both endpoint rods use the same center.  The midpoint direction is built
from the actual two endpoint parameters, including arcs crossing a turn.
-/

namespace DiskCovering.Geometry.Circle.ArcOwnerRadius
open DiskCovering.Geometry.Basic (dot dot_le_length_mul length sqNorm vadd vsmul vsub)

open Wheel.WheelTriangleGeometry DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section

theorem owner_projection {e c : Point} {r a : ℝ}
    (he : sqNorm e = 1)
    (hp : sqDist (arcPlus e a) c ≤ r^2)
    (hm : sqDist (arcMinus e a) c ≤ r^2) :
    Real.cos a - Real.sqrt (r^2-(Real.sin a)^2) ≤ dot c e := by
  let C := frame e c
  have hp' : (Real.cos a-C.1)^2+(Real.sin a-C.2)^2 ≤ r^2 := by
    rw [← frame_sqDist he, frame_arcPlus he] at hp
    simpa only [sqDist, C] using hp
  have hm' : (Real.cos a-C.1)^2+(-Real.sin a-C.2)^2 ≤ r^2 := by
    rw [← frame_sqDist he, frame_arcMinus he] at hm
    simpa only [sqDist, C] using hm
  have hrad : 0 ≤ r^2-(Real.sin a)^2 := by
    nlinarith [sq_nonneg (C.1-Real.cos a), sq_nonneg C.2]
  have hsquare := Real.sq_sqrt hrad
  have hsqrt := Real.sqrt_nonneg (r^2-(Real.sin a)^2)
  change Real.cos a-Real.sqrt (r^2-(Real.sin a)^2) ≤ C.1
  nlinarith [sq_nonneg C.2]

theorem owner_length {e c : Point} {r a : ℝ}
    (he : sqNorm e = 1)
    (hp : sqDist (arcPlus e a) c ≤ r^2)
    (hm : sqDist (arcMinus e a) c ≤ r^2) :
    Real.cos a - Real.sqrt (r^2-(Real.sin a)^2) ≤ length c := by
  have hproj := owner_projection he hp hm
  have hnorm : length e = 1 := by simp [length, he]
  have hdot := dot_le_length_mul c e
  rw [hnorm, mul_one] at hdot
  exact hproj.trans hdot

def midpointDirection (lo hi : ℝ) : Point :=
  (Real.cos (Real.pi*(lo+hi)), Real.sin (Real.pi*(lo+hi)))

theorem midpointDirection_sqNorm (lo hi : ℝ) :
    sqNorm (midpointDirection lo hi) = 1 := by
  exact Real.cos_sq_add_sin_sq _

theorem arcPlus_midpoint (lo hi : ℝ) :
    arcPlus (midpointDirection lo hi) (Real.pi*(hi-lo)) = boundaryPoint hi := by
  have hp : Real.pi*(lo+hi)+Real.pi*(hi-lo)=2*Real.pi*hi := by ring
  apply Prod.ext <;>
    dsimp [arcPlus, midpointDirection, vadd, vsmul, quarterTurn, boundaryPoint]
  ·
    rw [← hp, Real.cos_add]
    ring
  ·
    rw [← hp, Real.sin_add]
    ring

theorem arcMinus_midpoint (lo hi : ℝ) :
    arcMinus (midpointDirection lo hi) (Real.pi*(hi-lo)) = boundaryPoint lo := by
  have hp : Real.pi*(lo+hi)-Real.pi*(hi-lo)=2*Real.pi*lo := by ring
  apply Prod.ext <;>
    dsimp [arcMinus, midpointDirection, vsub, vsmul, quarterTurn, boundaryPoint]
  ·
    rw [← hp, Real.cos_sub]
    ring
  ·
    rw [← hp, Real.sin_sub]
    ring

/-- The lower bound is valid for any real lift of the actual arc endpoints. -/
theorem owner_length_of_endpoints {c : Point} {lo hi r : ℝ}
    (hlo : sqDist (boundaryPoint lo) c ≤ r^2)
    (hhi : sqDist (boundaryPoint hi) c ≤ r^2) :
    Real.cos (Real.pi*(hi-lo)) -
      Real.sqrt (r^2-Real.sin (Real.pi*(hi-lo))^2) ≤ length c := by
  apply owner_length (midpointDirection_sqNorm lo hi)
  · simpa only [arcPlus_midpoint] using hhi
  · simpa only [arcMinus_midpoint] using hlo

end
end DiskCovering.Geometry.Circle.ArcOwnerRadius
