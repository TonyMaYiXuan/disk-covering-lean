module

public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

namespace DiskCovering.N16.Lower.Classification

open Geometry.FiniteComplex.FiniteDirectedCycles

theorem owner_rotation_injective {n : ℕ} (i : Fin n)
    {a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (finRotate n)^[a] i = (finRotate n)^[b] i) : a = b := by
  have : NeZero n := i.neZero
  let a' : Fin n := ⟨a,ha⟩
  let b' : Fin n := ⟨b,hb⟩
  have ha' : i + a' = (finRotate n)^[a] i := by
    simpa [a',finCycle_apply] using congrFun (finCycle_eq_finRotate_iterate (k := a')) i
  have hb' : i + b' = (finRotate n)^[b] i := by
    simpa [b',finCycle_apply] using congrFun (finCycle_eq_finRotate_iterate (k := b')) i
  have hab : a' = b' := add_left_cancel (ha'.trans (h.trans hb'.symm))
  exact congrArg Fin.val hab

end DiskCovering.N16.Lower.Classification
