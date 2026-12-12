module

public import DiskCovering.N29.Lower.B16.K10.DiskPhysical
meta import DiskCovering.N29.Lower.B16.K10.DiskPhysical

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk
open Geometry.Basic (length)

private theorem selectedBranch_of_read {s : Complex} {k i : Nat} {f : Face}
    (loc : (branches s)[i]? = some f) (checked : search (insert f s) k = true) :
    selectedBranch s k i = true := by
  unfold selectedBranch
  rw [loc, ←search_eq_packed]
  exact checked

def firstRootFace : Face := {0,1,2}

private theorem firstRootFace_at : (branches (∅ : Complex))[0]? = some firstRootFace := by
  native_decide

private theorem firstChildren_bound : (branches ({firstRootFace} : Complex)).length ≤ 8 := by
  native_decide

abbrev firstGrandchild (i : Fin 8) : Bool :=
  fastBoundedBranch {firstRootFace} 12 i.val

private theorem firstRootFace_sub : ∀ g ∈ ({firstRootFace} : Complex), g ∈ pool := by native_decide

attribute [local irreducible] firstRootFace selectBranch in
theorem firstRoot_of_tail {f₀ : Face} (read0 : (branches {firstRootFace})[0]? = some f₀)
    (first : search (insert f₀ {firstRootFace}) 12 = true)
    (proved : ∀ i : Fin 7, firstGrandchild ⟨i.val + 1, by omega⟩ = true) :
    rootCase 0 = true :=
  selectedBranch_of_read firstRootFace_at
    (search_from_fastBounded_tail read0 firstChildren_bound firstRootFace_sub first proved)

end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk
