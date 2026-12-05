module

public import DiskCovering.N27.Lower.Candidate.Blocks.LaplaceData
meta import DiskCovering.N27.Lower.Candidate.Blocks.LaplaceData

@[expose] public section

namespace DiskCovering.N27.Candidate.ResponseData

open scoped Matrix BigOperators
open _root_.DiskCovering.Interval

theorem aeq30 : ∀ j : Fin 48, a30 j = aBar 30 j := by native_decide
theorem feq30 : ∀ j : Fin 15, f30 j = fBar 30 j := by native_decide
theorem ic30 : InverseAt 30 := by native_decide
theorem rc30 : ResponseAt 30 := by native_decide

theorem aeq31 : ∀ j : Fin 48, a31 j = aBar 31 j := by native_decide
theorem feq31 : ∀ j : Fin 15, f31 j = fBar 31 j := by native_decide
theorem ic31 : InverseAt 31 := by native_decide
theorem rc31 : ResponseAt 31 := by native_decide

theorem aeq32 : ∀ j : Fin 48, a32 j = aBar 32 j := by native_decide
theorem feq32 : ∀ j : Fin 15, f32 j = fBar 32 j := by native_decide
theorem ic32 : InverseAt 32 := by native_decide
theorem rc32 : ResponseAt 32 := by native_decide

theorem aeq33 : ∀ j : Fin 48, a33 j = aBar 33 j := by native_decide
theorem feq33 : ∀ j : Fin 15, f33 j = fBar 33 j := by native_decide
theorem ic33 : InverseAt 33 := by native_decide
theorem rc33 : ResponseAt 33 := by native_decide

theorem aeq34 : ∀ j : Fin 48, a34 j = aBar 34 j := by native_decide
theorem feq34 : ∀ j : Fin 15, f34 j = fBar 34 j := by native_decide
theorem ic34 : InverseAt 34 := by native_decide
theorem rc34 : ResponseAt 34 := by native_decide

theorem aeq35 : ∀ j : Fin 48, a35 j = aBar 35 j := by native_decide
theorem feq35 : ∀ j : Fin 15, f35 j = fBar 35 j := by native_decide
theorem ic35 : InverseAt 35 := by native_decide
theorem rc35 : ResponseAt 35 := by native_decide

end DiskCovering.N27.Candidate.ResponseData
