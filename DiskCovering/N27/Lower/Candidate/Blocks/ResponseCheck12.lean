module

public import DiskCovering.N27.Lower.Candidate.Blocks.LaplaceData
meta import DiskCovering.N27.Lower.Candidate.Blocks.LaplaceData

@[expose] public section

namespace DiskCovering.N27.Candidate.ResponseData

open scoped Matrix BigOperators
open _root_.DiskCovering.Interval

theorem aeq12 : ∀ j : Fin 48, a12 j = aBar 12 j := by native_decide
theorem feq12 : ∀ j : Fin 15, f12 j = fBar 12 j := by native_decide
theorem ic12 : InverseAt 12 := by native_decide
theorem rc12 : ResponseAt 12 := by native_decide

theorem aeq13 : ∀ j : Fin 48, a13 j = aBar 13 j := by native_decide
theorem feq13 : ∀ j : Fin 15, f13 j = fBar 13 j := by native_decide
theorem ic13 : InverseAt 13 := by native_decide
theorem rc13 : ResponseAt 13 := by native_decide

theorem aeq14 : ∀ j : Fin 48, a14 j = aBar 14 j := by native_decide
theorem feq14 : ∀ j : Fin 15, f14 j = fBar 14 j := by native_decide
theorem ic14 : InverseAt 14 := by native_decide
theorem rc14 : ResponseAt 14 := by native_decide

theorem aeq15 : ∀ j : Fin 48, a15 j = aBar 15 j := by native_decide
theorem feq15 : ∀ j : Fin 15, f15 j = fBar 15 j := by native_decide
theorem ic15 : InverseAt 15 := by native_decide
theorem rc15 : ResponseAt 15 := by native_decide

theorem aeq16 : ∀ j : Fin 48, a16 j = aBar 16 j := by native_decide
theorem feq16 : ∀ j : Fin 15, f16 j = fBar 16 j := by native_decide
theorem ic16 : InverseAt 16 := by native_decide
theorem rc16 : ResponseAt 16 := by native_decide

theorem aeq17 : ∀ j : Fin 48, a17 j = aBar 17 j := by native_decide
theorem feq17 : ∀ j : Fin 15, f17 j = fBar 17 j := by native_decide
theorem ic17 : InverseAt 17 := by native_decide
theorem rc17 : ResponseAt 17 := by native_decide

end DiskCovering.N27.Candidate.ResponseData
