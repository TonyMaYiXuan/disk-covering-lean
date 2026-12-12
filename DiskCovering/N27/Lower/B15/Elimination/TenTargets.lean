module

public import DiskCovering.N27.Lower.B15.Elimination.TenRelabel
meta import DiskCovering.N27.Lower.B15.Elimination.TenRelabel
public import DiskCovering.N27.Lower.B15.K10.OrderedSupportData
meta import DiskCovering.N27.Lower.B15.K10.OrderedSupportData

@[expose] public section


/-! The original 2967 numbered words have one actual data provider. The
annulus and ordered-composition consumers read those same decoded words. -/
namespace DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenTargets
open scoped BigOperators

def word (w : Fin 2967) (j : Fin 10) : Fin 4 :=
  ⟨K10.Classification.B15TenOrderedSupportData.table.word 3 w j,
    Nat.mod_lt _ (by decide : 0 < 4)⟩

def support : Fin 2967 → Fin 10 → Fin 15 :=
  K10.Classification.B15TenOrderedSupportData.table.support (by decide : 0 < 15) 3

theorem word_provider_binding (w : Fin 2967) (j : Fin 10) :
    (word w j).val = K10.Classification.B15TenOrderedSupportData.table.word 3 w j := rfl

theorem word_sum : ∀ w : Fin 2967, (∑ j, (word w j).val) = 15 := by
  native_decide

theorem support_binding : ∀ w j, (support w j).val =
    (∑ i : Fin 10, if i.val < j.val then (word w i).val else 0)%15 := by
  intro w j
  rfl

end DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenTargets
