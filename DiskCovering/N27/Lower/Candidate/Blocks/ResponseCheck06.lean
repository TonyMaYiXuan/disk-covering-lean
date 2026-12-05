module

public import DiskCovering.N27.Lower.Candidate.Blocks.LaplaceData
meta import DiskCovering.N27.Lower.Candidate.Blocks.LaplaceData

@[expose] public section

namespace DiskCovering.N27.Candidate.ResponseData

open scoped Matrix BigOperators
open _root_.DiskCovering.Interval

theorem aeq6 : ∀ j : Fin 48, a6 j = aBar 6 j := by native_decide
theorem feq6 : ∀ j : Fin 15, f6 j = fBar 6 j := by native_decide
theorem ic6 : InverseAt 6 := by native_decide
theorem rc6 : ResponseAt 6 := by native_decide

theorem aeq7 : ∀ j : Fin 48, a7 j = aBar 7 j := by native_decide
theorem feq7 : ∀ j : Fin 15, f7 j = fBar 7 j := by native_decide
theorem ic7 : InverseAt 7 := by native_decide
theorem rc7 : ResponseAt 7 := by native_decide

theorem aeq8 : ∀ j : Fin 48, a8 j = aBar 8 j := by native_decide
theorem feq8 : ∀ j : Fin 15, f8 j = fBar 8 j := by native_decide
theorem ic8 : InverseAt 8 := by native_decide
theorem rc8 : ResponseAt 8 := by native_decide

theorem aeq9 : ∀ j : Fin 48, a9 j = aBar 9 j := by native_decide
theorem feq9 : ∀ j : Fin 15, f9 j = fBar 9 j := by native_decide
theorem ic9 : InverseAt 9 := by native_decide
theorem rc9 : ResponseAt 9 := by native_decide

theorem aeq10 : ∀ j : Fin 48, a10 j = aBar 10 j := by native_decide
theorem feq10 : ∀ j : Fin 15, f10 j = fBar 10 j := by native_decide
theorem ic10 : InverseAt 10 := by native_decide
theorem rc10 : ResponseAt 10 := by native_decide

theorem aeq11 : ∀ j : Fin 48, a11 j = aBar 11 j := by native_decide
theorem feq11 : ∀ j : Fin 15, f11 j = fBar 11 j := by native_decide
theorem ic11 : InverseAt 11 := by native_decide
theorem rc11 : ResponseAt 11 := by native_decide

end DiskCovering.N27.Candidate.ResponseData
