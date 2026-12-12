module

public import DiskCovering.N16.Lower.Classification.PriceWData
meta import DiskCovering.N16.Lower.Classification.PriceWData

@[expose] public section

/-! Bounded gates over the same indexed W input table. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

/-- Actual rows 0–15. -/
theorem wCells_gate00 : ∀ j : Fin 16,
    wCellCheck (wCells ⟨0+j.val, by omega⟩) = true := by
  native_decide

/-- Actual rows 16–31. -/
theorem wCells_gate01 : ∀ j : Fin 16,
    wCellCheck (wCells ⟨16+j.val, by omega⟩) = true := by
  native_decide

/-- Actual rows 32–47. -/
theorem wCells_gate02 : ∀ j : Fin 16,
    wCellCheck (wCells ⟨32+j.val, by omega⟩) = true := by
  native_decide

/-- Actual rows 48–63. -/
theorem wCells_gate03 : ∀ j : Fin 16,
    wCellCheck (wCells ⟨48+j.val, by omega⟩) = true := by
  native_decide

/-- Actual rows 64–79. -/
theorem wCells_gate04 : ∀ j : Fin 16,
    wCellCheck (wCells ⟨64+j.val, by omega⟩) = true := by
  native_decide

/-- Actual rows 80–94. -/
theorem wCells_gate05 : ∀ j : Fin 15,
    wCellCheck (wCells ⟨80+j.val, by omega⟩) = true := by
  native_decide

end DiskCovering.N16.Lower.Classification
