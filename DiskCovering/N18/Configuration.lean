module

public import DiskCovering.N18.Root.Geometry
meta import DiskCovering.N18.Root.Geometry
public import DiskCovering.Geometry.Basic.Rotation
meta import DiskCovering.Geometry.Basic.Rotation

@[expose] public section

namespace DiskCovering.N18
noncomputable section

def sourceCenters : Fin 18 → Point := Root.sourceCenter Root.vector
def sourceAnchors : Fin 12 → Point := Root.anchor Root.vector
def sourceWitnesses : Fin 16 → Point := Root.activeWitness Root.vector

theorem sourceCenter_zero_x_pos : 0 < (sourceCenters 0).1 := by
  have h : (0 : ℚ) < Root.x0Q 22-Root.innerRadius := by native_decide
  have hc : (0 : ℝ) < (Root.x0Q 22 : ℝ)-(Root.innerRadius : ℝ) := by exact_mod_cast h
  have hb := (Root.coordinate_bounds 22).1
  change 0 < Root.vector 22
  linarith

theorem sourceCenter_zero_sqNorm_pos : 0 < sqNorm (sourceCenters 0) := by
  have h := sourceCenter_zero_x_pos
  dsimp [sqNorm]
  nlinarith [sq_nonneg (sourceCenters 0).2]

/-- The public orientation sends the first source center to the positive
x-axis. It is the rotation specified by `configuration/critical/definition.json`. -/
def publicRotation : Rotation :=
  Rotation.align (sourceCenters 0) sourceCenter_zero_sqNorm_pos

def centers : Fin 18 → Point := fun i => publicRotation.apply (sourceCenters i)
def anchors (i : Fin 12) : Point := publicRotation.apply (sourceAnchors i)
def witnesses (i : Fin 16) : Point := publicRotation.apply (sourceWitnesses i)

theorem center_zero_axis :
    centers 0 = (Real.sqrt (sqNorm (sourceCenters 0)),0) :=
  Rotation.align_axis (sourceCenters 0) sourceCenter_zero_sqNorm_pos

theorem centers_sqDist (i j : Fin 18) :
    sqDist (centers i) (centers j) = sqDist (sourceCenters i) (sourceCenters j) :=
  publicRotation.sqDist_apply _ _

theorem covers_centers_iff : covers 18 centers radius ↔ covers 18 sourceCenters radius :=
  publicRotation.covers_apply sourceCenters radius

theorem anchors_sqNorm (i : Fin 12) : sqNorm (anchors i) = 1 := by
  rw [anchors,publicRotation.sqNorm_apply]
  exact Root.anchor_sqNorm i

end
end DiskCovering.N18
