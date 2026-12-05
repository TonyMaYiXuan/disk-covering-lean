module

public import DiskCovering.N7.Root.ExactRoot
public import DiskCovering.Geometry.Wheel.RegularWheelUpper

@[expose] public section

/-! The regular wheel at radius one half in the public orientation. -/

namespace DiskCovering.N7

open DiskCovering.UnitDiskVoronoi

noncomputable section

/-- Rotate the regular wheel to the orientation of the retained configuration. -/
def centers : Fin 7 → Point := fun i =>
  rotatePoint (-(1 / 12)) (RegularWheel.centers 6 radius i)

private theorem rotate_vsmul (t a : ℝ) (p : Point) :
    rotatePoint t (vsmul a p) = vsmul a (rotatePoint t p) := by
  unfold rotatePoint vsmul
  apply Prod.ext <;> ring

/-- Exact orientation and scale of the six retained outer centers. -/
theorem centers_outer (i : Fin 6) :
    centers i.succ = vsmul (Real.sqrt 3 / 2) (boundaryPoint ((i.val : ℝ) / 6)) := by
  change rotatePoint (-(1 / 12))
    (vsmul (2 * radius * Real.cos (Real.pi / 6))
      (boundaryPoint (((i.val : ℝ) + 1 / 2) / 6))) = _
  rw [rotate_vsmul, rotatePoint_boundaryPoint]
  rw [show ((i.val : ℝ) + 1 / 2) / 6 + -(1 / 12) = (i.val : ℝ) / 6 by ring,
    Real.cos_pi_div_six]
  congr 1
  dsimp [radius]
  ring

theorem center_origin : centers 0 = (0, 0) := by
  simp [centers, RegularWheel.centers, RegularWheel.withOrigin, rotatePoint]

end
end DiskCovering.N7
