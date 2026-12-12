module

public import DiskCovering.N7.Configuration

@[expose] public section

namespace DiskCovering.N7.Upper
open Geometry.Basic (sqNorm unitDisk_iff vsub)

open Geometry.UnitDiskVoronoi

private theorem rotate_inverse (t : ℝ) (p : Point) :
    rotatePoint (-t) (rotatePoint t p) = p := by
  have htrig := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
  have hx := congrArg (fun a : ℝ => a * p.1) htrig
  have hy := congrArg (fun a : ℝ => a * p.2) htrig
  unfold rotatePoint
  rw [show 2 * Real.pi * -t = -(2 * Real.pi * t) by ring,
    Real.cos_neg, Real.sin_neg]
  apply Prod.ext <;> dsimp <;> nlinarith only [hx, hy]

private theorem sqDist_rotate (t : ℝ) (p q : Point) :
    sqDist (rotatePoint t p) (rotatePoint t q) = sqDist p q := by
  change sqNorm (vsub (rotatePoint t p) (rotatePoint t q)) = sqNorm (vsub p q)
  rw [rotatePoint_vsub, sqNorm_rotatePoint]

private theorem wheel_relation :
    radius * (1 + 2 * Real.cos (2 * Real.pi / 6)) = 1 := by
  rw [show 2 * Real.pi / (6 : ℝ) = Real.pi / 3 by ring,
    Real.cos_pi_div_three]
  norm_num [radius, Root.radius]

theorem actual_cover : covers 7 centers radius := by
  have hwheel : covers 7 (Geometry.Wheel.RegularWheel.centers 6 radius) radius :=
    Geometry.Wheel.RegularWheel.regularWheel_covers (by norm_num) (by norm_num [radius, Root.radius])
      (by norm_num [radius, Root.radius]) wheel_relation
  refine ⟨by norm_num [radius, Root.radius], ?_⟩
  intro p hp
  have hp' : inUnitDisk (rotatePoint (1 / 12) p) := by
    apply (unitDisk_iff _).2
    rw [sqNorm_rotatePoint]
    exact (unitDisk_iff p).1 hp
  obtain ⟨i, hi⟩ := hwheel.2 _ hp'
  refine ⟨i, ?_⟩
  have hd := sqDist_rotate (-(1 / 12)) (rotatePoint (1 / 12) p)
    (Geometry.Wheel.RegularWheel.centers 6 radius i)
  rw [rotate_inverse] at hd
  change sqDist p (rotatePoint (-(1 / 12)) (Geometry.Wheel.RegularWheel.centers 6 radius i)) ≤ radius ^ 2
  rw [hd]
  exact hi

end DiskCovering.N7.Upper
