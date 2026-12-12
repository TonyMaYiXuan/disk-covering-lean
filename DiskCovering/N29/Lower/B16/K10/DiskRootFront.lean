module

public import DiskCovering.N29.Lower.B16.K10.DiskRootAddress
meta import DiskCovering.N29.Lower.B16.K10.DiskRootAddress

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk

abbrev secondFront (i : Fin 3) : Bool := fastBoundedBranch secondSeed 11 i.val
abbrev thirdFront (i : Fin 5) : Bool := fastBoundedBranch thirdSeed 10 i.val

private theorem secondSeed_sub : ∀ g ∈ secondSeed, g ∈ pool := by native_decide
private theorem thirdSeed_sub : ∀ g ∈ thirdSeed, g ∈ pool := by native_decide

attribute [local irreducible] secondFace thirdFace branches in
theorem secondFront_search (pass : ∀ i : Fin 5, thirdFront i = true) :
    search thirdSeed 11 = true :=
  search_from_fastBounded thirdWidth thirdSeed_sub pass

attribute [local irreducible] secondFace thirdFace branches in
theorem firstGrandchild_search (base : search thirdSeed 11 = true)
    (pass : ∀ i : Fin 2, secondFront ⟨i.val + 1, by omega⟩ = true) :
    search secondSeed 12 = true :=
  search_from_fastBounded_tail thirdFace_at secondWidth secondSeed_sub base pass

attribute [local irreducible] secondFace thirdFace branches in
theorem firstRoot_from_front (base : search secondSeed 12 = true)
    (pass : ∀ i : Fin 7, firstGrandchild ⟨i.val + 1, by omega⟩ = true) :
    rootCase 0 = true :=
  firstRoot_of_tail secondFace_at base pass

end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk
