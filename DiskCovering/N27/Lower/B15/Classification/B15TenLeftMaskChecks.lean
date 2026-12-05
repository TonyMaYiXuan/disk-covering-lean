module

public import DiskCovering.N27.Lower.B15.Classification.B15TenLeftMaskData
meta import DiskCovering.N27.Lower.B15.Classification.B15TenLeftMaskData

@[expose] public section

namespace DiskCovering.N27.Classification.B15TenLeftMasks

theorem all_bits (x : Fin 1024) : All.testBit x.val = true := by
  have h : ∀ x : Fin 1024, All.testBit x.val = true := by native_decide
  exact h x

private theorem bound0 : ∀ b : Fin 10, ∀ x : Fin 1024, Binding 0 b x := by native_decide
private theorem bound1 : ∀ b : Fin 10, ∀ x : Fin 1024, Binding 1 b x := by native_decide
private theorem bound2 : ∀ b : Fin 10, ∀ x : Fin 1024, Binding 2 b x := by native_decide
private theorem bound3 : ∀ b : Fin 10, ∀ x : Fin 1024, Binding 3 b x := by native_decide
private theorem bound4 : ∀ b : Fin 10, ∀ x : Fin 1024, Binding 4 b x := by native_decide
private theorem bound5 : ∀ b : Fin 10, ∀ x : Fin 1024, Binding 5 b x := by native_decide
private theorem bound6 : ∀ b : Fin 10, ∀ x : Fin 1024, Binding 6 b x := by native_decide
private theorem bound7 : ∀ b : Fin 10, ∀ x : Fin 1024, Binding 7 b x := by native_decide
private theorem bound8 : ∀ b : Fin 10, ∀ x : Fin 1024, Binding 8 b x := by native_decide
private theorem bound9 : ∀ b : Fin 10, ∀ x : Fin 1024, Binding 9 b x := by native_decide

theorem binding (a b : Fin 10) (x : Fin 1024) : Binding a b x := by
  fin_cases a
  · exact bound0 b x
  · exact bound1 b x
  · exact bound2 b x
  · exact bound3 b x
  · exact bound4 b x
  · exact bound5 b x
  · exact bound6 b x
  · exact bound7 b x
  · exact bound8 b x
  · exact bound9 b x

end DiskCovering.N27.Classification.B15TenLeftMasks
