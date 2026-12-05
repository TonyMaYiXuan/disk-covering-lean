module

public import DiskCovering.N27.Lower.Candidate.Blocks.LaplaceData
meta import DiskCovering.N27.Lower.Candidate.Blocks.LaplaceData

@[expose] public section

namespace DiskCovering.N27.Candidate.ResponseData

open scoped Matrix BigOperators
open _root_.DiskCovering.Interval

theorem aeq0 : ∀ j : Fin 48, a0 j = aBar 0 j := by native_decide
theorem feq0 : ∀ j : Fin 15, f0 j = fBar 0 j := by native_decide
theorem ic0 : InverseAt 0 := by native_decide
theorem rc0 : ResponseAt 0 := by native_decide

theorem aeq1 : ∀ j : Fin 48, a1 j = aBar 1 j := by native_decide
theorem feq1 : ∀ j : Fin 15, f1 j = fBar 1 j := by native_decide
theorem ic1 : InverseAt 1 := by native_decide
theorem rc1 : ResponseAt 1 := by native_decide

theorem aeq2 : ∀ j : Fin 48, a2 j = aBar 2 j := by native_decide
theorem feq2 : ∀ j : Fin 15, f2 j = fBar 2 j := by native_decide
theorem ic2 : InverseAt 2 := by native_decide
theorem rc2 : ResponseAt 2 := by native_decide

theorem aeq3 : ∀ j : Fin 48, a3 j = aBar 3 j := by native_decide
theorem feq3 : ∀ j : Fin 15, f3 j = fBar 3 j := by native_decide
theorem ic3 : InverseAt 3 := by native_decide
theorem rc3 : ResponseAt 3 := by native_decide

theorem aeq4 : ∀ j : Fin 48, a4 j = aBar 4 j := by native_decide
theorem feq4 : ∀ j : Fin 15, f4 j = fBar 4 j := by native_decide
theorem ic4 : InverseAt 4 := by native_decide
theorem rc4 : ResponseAt 4 := by native_decide

theorem aeq5 : ∀ j : Fin 48, a5 j = aBar 5 j := by native_decide
theorem feq5 : ∀ j : Fin 15, f5 j = fBar 5 j := by native_decide
theorem ic5 : InverseAt 5 := by native_decide
theorem rc5 : ResponseAt 5 := by native_decide

end DiskCovering.N27.Candidate.ResponseData
