module

public import DiskCovering.N29.Lower.B16.K10.DiskPhysical
public import DiskCovering.N29.Lower.B16.K10.DiskRootThreePacked
meta import DiskCovering.N29.Lower.B16.K10.DiskPhysical
meta import DiskCovering.N29.Lower.B16.K10.DiskRootThreePacked

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk
open Geometry.Basic (length)

private theorem selectedBranch_of_read {s : Complex} {k i : Nat} {f : Face}
    (loc : (branches s)[i]? = some f) (checked : search (insert f s) k = true) :
    selectedBranch s k i = true := by
  unfold selectedBranch
  rw [loc, ← search_eq_packed]
  exact checked

private theorem selectedBranch_of_fastSelected {s : Complex} {k i : ℕ}
    (hsub : ∀ f ∈ s, f ∈ pool)
    (h : fastSelectedBranch s k i = true) :
    selectedBranch s k i = true := by
  unfold fastSelectedBranch at h
  cases loc : (branches s)[i]? with
  | none => rw [loc] at h; contradiction
  | some f =>
    rw [loc] at h
    have hsub' : ∀ g ∈ insert f s, g ∈ pool := fun g hg =>
      (Finset.mem_insert.mp hg).elim (fun eq => eq ▸ branches_subset_pool (List.mem_of_getElem? loc)) (hsub g)
    exact selectedBranch_of_read loc (RootThreePacked.fastSearch_sound hsub' k h)

theorem rootCase_of_fast (i : Fin 7) (h : fastSelectedBranch ∅ 13 i.val = true) :
    rootCase i = true :=
  selectedBranch_of_fastSelected
    (fun _ hf => False.elim (Finset.notMem_empty _ hf))
    h

def rootThreeFace : Face := {0,1,9}

private theorem rootThreeFace_at : (branches (∅ : Complex))[3]? = some rootThreeFace := by
  native_decide

private theorem rootThreeFace_mem_pool : rootThreeFace ∈ pool := by
  native_decide

private theorem rootThreeChildren_bound : (branches ({rootThreeFace} : Complex)).length ≤ 5 := by
  native_decide

abbrev rootThreeChild (i : Fin 5) : Bool :=
  fastBoundedBranch {rootThreeFace} 12 i.val

attribute [local irreducible] rootThreeFace selectBranch in
theorem rootThree_of_children (proved : ∀ i : Fin 5, rootThreeChild i = true) :
    rootCase 3 = true :=
  selectedBranch_of_read rootThreeFace_at
    (search_from_fastBounded rootThreeChildren_bound
      (fun _ hf => (Finset.mem_singleton.mp hf) ▸ rootThreeFace_mem_pool)
      proved)

end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk
