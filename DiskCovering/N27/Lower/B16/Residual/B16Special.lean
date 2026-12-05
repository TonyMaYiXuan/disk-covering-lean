module

public import DiskCovering.N27.Lower.B16.Residual.B16SpecialData

@[expose] public section

/-! The positive-scope source and the compound source share physical points. -/
namespace DiskCovering.N27.Residual

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem b16Positive230_checked : b16Positive230.check = true := by decide +kernel

theorem b16Positive230_scope : b16Positive230.positiveScope = true := by decide +kernel

theorem b16CompoundReference_checked : b16CompoundReference.check = true := by
  decide +kernel

theorem b16CompoundAlternatives_checked :
    checkList b16CompoundAlternatives = true := by decide +kernel

theorem b16CompoundReference_full :
    b16CompoundReference.positiveScope = false := by decide +kernel

theorem b16CompoundAlternatives_geometry {d : Data}
    (hd : d ∈ b16CompoundAlternatives) :
    d.geometry = b16CompoundReference.geometry := by
  simp only [b16CompoundAlternatives, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> rfl

theorem b16CompoundAlternatives_energy_le {d : Data}
    (hd : d ∈ b16CompoundAlternatives) {n : ℕ} (c : Fin n → Point)
    (p : Placement n) (r : ℝ) (h : p.Premises b16CompoundReference c r) :
    p.energy d c ≤ r ^ 2 := by
  apply Placement.energy_le_sq (checkList_sound b16CompoundAlternatives_checked d hd)
  exact Placement.transport_full b16CompoundReference_full
    (b16CompoundAlternatives_geometry hd).symm h

end DiskCovering.N27.Residual
