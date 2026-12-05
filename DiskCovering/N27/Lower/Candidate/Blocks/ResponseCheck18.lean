module

public import DiskCovering.N27.Lower.Candidate.Blocks.LaplaceData
meta import DiskCovering.N27.Lower.Candidate.Blocks.LaplaceData

@[expose] public section

namespace DiskCovering.N27.Candidate.ResponseData

open scoped Matrix BigOperators
open _root_.DiskCovering.Interval

theorem aeq18 : ∀ j : Fin 48, a18 j = aBar 18 j := by native_decide
theorem feq18 : ∀ j : Fin 15, f18 j = fBar 18 j := by native_decide
theorem ic18 : InverseAt 18 := by native_decide
theorem rc18 : ResponseAt 18 := by native_decide

theorem aeq19 : ∀ j : Fin 48, a19 j = aBar 19 j := by native_decide
theorem feq19 : ∀ j : Fin 15, f19 j = fBar 19 j := by native_decide
theorem ic19 : InverseAt 19 := by native_decide
theorem rc19 : ResponseAt 19 := by native_decide

theorem aeq20 : ∀ j : Fin 48, a20 j = aBar 20 j := by native_decide
theorem feq20 : ∀ j : Fin 15, f20 j = fBar 20 j := by native_decide
theorem ic20 : InverseAt 20 := by native_decide
theorem rc20 : ResponseAt 20 := by native_decide

theorem aeq21 : ∀ j : Fin 48, a21 j = aBar 21 j := by native_decide
theorem feq21 : ∀ j : Fin 15, f21 j = fBar 21 j := by native_decide
theorem ic21 : InverseAt 21 := by native_decide
theorem rc21 : ResponseAt 21 := by native_decide

theorem aeq22 : ∀ j : Fin 48, a22 j = aBar 22 j := by native_decide
theorem feq22 : ∀ j : Fin 15, f22 j = fBar 22 j := by native_decide
theorem ic22 : InverseAt 22 := by native_decide
theorem rc22 : ResponseAt 22 := by native_decide

theorem aeq23 : ∀ j : Fin 48, a23 j = aBar 23 j := by native_decide
theorem feq23 : ∀ j : Fin 15, f23 j = fBar 23 j := by native_decide
theorem ic23 : InverseAt 23 := by native_decide
theorem rc23 : ResponseAt 23 := by native_decide

end DiskCovering.N27.Candidate.ResponseData
