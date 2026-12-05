module

public import DiskCovering.N27.Root.Existence
public import DiskCovering.N27.Root.Target
import all DiskCovering.N27.Root.Target
public import DiskCovering.Basic

@[expose] public section

namespace DiskCovering.N27

def RootGoal : Prop := ∃! z : Fin 8 → ℝ, Root.IsRoot z

theorem actual_root : RootGoal := Root.exists_unique

theorem radius_eq_root_coordinate (hroot : RootGoal)
    {z : Fin 8 → ℝ} (hz : Root.IsRoot z) : radius = z 4 := by
  obtain ⟨w, _, unique⟩ := hroot
  exact congrArg (fun v : Root.Vector => v 4)
    ((unique Root.exactRoot Root.exactRoot_isRoot).trans (unique z hz).symm)

theorem exists_root_at_radius (hroot : RootGoal) :
    ∃ z : Fin 8 → ℝ, Root.IsRoot z ∧ radius = z 4 := by
  obtain ⟨z, hz, _⟩ := hroot
  exact ⟨z, hz, congrArg (fun v : Root.Vector => v 4) hz.eq_exactRoot.symm⟩

theorem radius_eq_exactRoot : radius = Root.exactRoot 4 := (rfl)

theorem radius_pos : 0 < radius := radiusAt_pos Root.exactRoot_isRoot

theorem radius_lt_upperRadius : radius < upperRadius := radiusAt_lt_upperRadius Root.exactRoot_isRoot




end DiskCovering.N27
