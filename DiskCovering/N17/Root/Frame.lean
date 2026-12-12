module

public import DiskCovering.N17.Root.Isolation
meta import DiskCovering.N17.Root.Isolation
public import DiskCovering.N17.Root.RecoveryBox
meta import DiskCovering.N17.Root.RecoveryBox
public import DiskCovering.N17.Root.Recovery
meta import DiskCovering.N17.Root.Recovery
public import DiskCovering.Geometry.Basic.Rotation
meta import DiskCovering.Geometry.Basic.Rotation

@[expose] public section

/-! The actual 157-coordinate root and its canonical orientation. Center 0 is
aligned with the positive horizontal axis. All centers and anchors use this
same rotation. -/

namespace DiskCovering.N17.Root
open Geometry.Basic (Rotation sqNorm)

noncomputable def sourceRoot : Fin 157 → ℝ := recovered exactRoot
noncomputable def sourceCenters : Fin 17 → Point := OriginalData.centers sourceRoot
noncomputable def sourceAnchors : Fin 12 → Point := OriginalData.anchors sourceRoot

theorem sourceRoot_box : OriginalData.Box sourceRoot :=
  recovered_box exactRoot_specification

theorem sourceRoot_radius : sourceRoot 82 = radius^2 := by
  rw [sourceRoot, recovered_squaredRadius, radius_squared]

theorem source_radius_identity : Real.sqrt (sourceRoot 82) = radius := by
  rw [sourceRoot, recovered_squaredRadius]
  rfl

theorem source_rods (e : Fin 63) :
    sqDist (OriginalData.node sourceRoot (OriginalData.edges e).1)
      (OriginalData.node sourceRoot (OriginalData.edges e).2) = radius^2 := by
  rw [← sourceRoot_radius]
  exact recovered_rods exactRoot_specification e

theorem source_anchors_unit (i : Fin 12) : sqNorm (sourceAnchors i) = 1 :=
  recovered_units exactRoot_specification i

theorem source_center_zero_positive : 0 < (sourceCenters 0).1 := by
  have hb := (abs_le.mp (sourceRoot_box (22 : Fin 157))).1
  have hp : 0 < OriginalData.center 22 - OriginalData.boxRadius := by native_decide
  have hpR : 0 < (OriginalData.center 22 : ℝ) - (OriginalData.boxRadius : ℝ) := by
    exact_mod_cast hp
  change 0 < sourceRoot 22
  linarith

theorem source_center_zero_nonzero : 0 < sqNorm (sourceCenters 0) := by
  have hp := source_center_zero_positive
  have hs := sq_pos_of_pos hp
  dsimp [sqNorm]
  nlinarith [sq_nonneg (sourceCenters 0).2]

/-- The one fixed, orientation-preserving rotation at the specified root. -/
noncomputable def coordinateFrame : Rotation :=
  Geometry.Basic.Rotation.align (sourceCenters 0) source_center_zero_nonzero

noncomputable def centers : Fin 17 → Point := fun i => coordinateFrame.apply (sourceCenters i)
noncomputable def anchors (i : Fin 12) : Point := coordinateFrame.apply (sourceAnchors i)

theorem center_zero_axis : centers 0 = (Real.sqrt (sqNorm (sourceCenters 0)), 0) :=
  Geometry.Basic.Rotation.align_axis (sourceCenters 0) source_center_zero_nonzero

theorem public_anchor_norm (i : Fin 12) : sqNorm (anchors i) = 1 := by
  rw [anchors, Geometry.Basic.Rotation.sqNorm_apply, source_anchors_unit]

theorem public_center_distances (i j : Fin 17) :
    sqDist (centers i) (centers j) = sqDist (sourceCenters i) (sourceCenters j) :=
  coordinateFrame.sqDist_apply _ _

end DiskCovering.N17.Root
