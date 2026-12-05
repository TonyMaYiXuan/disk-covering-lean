module

public import DiskCovering.N27.Lower.Candidate.Blocks.LaplaceData
meta import DiskCovering.N27.Lower.Candidate.Blocks.LaplaceData

@[expose] public section

namespace DiskCovering.N27.Candidate.ResponseData

open scoped Matrix BigOperators
open _root_.DiskCovering.Interval

theorem aeq24 : ∀ j : Fin 48, a24 j = aBar 24 j := by native_decide
theorem feq24 : ∀ j : Fin 15, f24 j = fBar 24 j := by native_decide
theorem ic24 : InverseAt 24 := by native_decide
theorem rc24 : ResponseAt 24 := by native_decide

theorem aeq25 : ∀ j : Fin 48, a25 j = aBar 25 j := by native_decide
theorem feq25 : ∀ j : Fin 15, f25 j = fBar 25 j := by native_decide
theorem ic25 : InverseAt 25 := by native_decide
theorem rc25 : ResponseAt 25 := by native_decide

theorem aeq26 : ∀ j : Fin 48, a26 j = aBar 26 j := by native_decide
theorem feq26 : ∀ j : Fin 15, f26 j = fBar 26 j := by native_decide
theorem ic26 : InverseAt 26 := by native_decide
theorem rc26 : ResponseAt 26 := by native_decide

theorem aeq27 : ∀ j : Fin 48, a27 j = aBar 27 j := by native_decide
theorem feq27 : ∀ j : Fin 15, f27 j = fBar 27 j := by native_decide
theorem ic27 : InverseAt 27 := by native_decide
theorem rc27 : ResponseAt 27 := by native_decide

theorem aeq28 : ∀ j : Fin 48, a28 j = aBar 28 j := by native_decide
theorem feq28 : ∀ j : Fin 15, f28 j = fBar 28 j := by native_decide
theorem ic28 : InverseAt 28 := by native_decide
theorem rc28 : ResponseAt 28 := by native_decide

theorem aeq29 : ∀ j : Fin 48, a29 j = aBar 29 j := by native_decide
theorem feq29 : ∀ j : Fin 15, f29 j = fBar 29 j := by native_decide
theorem ic29 : InverseAt 29 := by native_decide
theorem rc29 : ResponseAt 29 := by native_decide

end DiskCovering.N27.Candidate.ResponseData
