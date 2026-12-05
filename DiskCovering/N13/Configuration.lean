module

public import DiskCovering.N13.Root.RadiusBounds
public import DiskCovering.Geometry.Basic.Rotation
meta import DiskCovering.N13.Root.Checker
meta import DiskCovering.N13.Root.Input
meta import DiskCovering.N13.Root.RadiusBounds
meta import DiskCovering.Geometry.Basic.Rotation

@[expose] public section

namespace DiskCovering.N13

/-- Node zero is the fixed source anchor. Nodes 10 through 22 are centers. -/
noncomputable def nodeAt (x : Root.Index → ℝ) (v : Fin 32) : Point :=
  if v = 0 then (1, 0) else
    (x ⟨2*v.val-2, by omega⟩, x ⟨2*v.val-1, by omega⟩)

noncomputable def sourceNode (v : Fin 32) : Point :=
  if v = 0 then (1, 0) else
    (Root.exactRoot ⟨2*v.val-2, by omega⟩, Root.exactRoot ⟨2*v.val-1, by omega⟩)

theorem sourceNode_eq : sourceNode = nodeAt Root.exactRoot := rfl

noncomputable def sourceCenter (i : Fin 13) : Point :=
  sourceNode ⟨10+i.val, by omega⟩

theorem direction_positive : 0 < sqNorm (sourceCenter 0) := by
  have hc : 0 < Root.midpointQ 18 - Root.boxWidth := by native_decide
  have hl : 0 < (Root.midpointQ 18 : ℝ) - (Root.boxWidth : ℝ) := by exact_mod_cast hc
  have hx := (abs_le.mp (Root.exactRoot_mem 18)).1
  have hxpos : 0 < Root.exactRoot 18 := by linarith
  change 0 < (Root.exactRoot 18)^2 + (Root.exactRoot 19)^2
  positivity

noncomputable def frame : Rotation := Rotation.align (sourceCenter 0) direction_positive

noncomputable def centers : Fin 13 → Point := fun i => frame.apply (sourceCenter i)

theorem centers_zero : centers 0 = (Real.sqrt (sqNorm (sourceCenter 0)), 0) :=
  Rotation.align_axis _ _

theorem covers_iff_source : covers 13 centers radius ↔ covers 13 sourceCenter radius :=
  frame.covers_apply sourceCenter radius

end DiskCovering.N13
