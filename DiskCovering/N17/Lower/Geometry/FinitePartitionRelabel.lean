module

public import DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift

@[expose] public section

/-! Relabelling a finite set by two disjoint injective blocks.
The construction uses all labels, not a possibly noninjective map into a
larger physical point set.  It is independent of any point coordinates.
-/

namespace DiskCovering.N17.Lower.Geometry.FinitePartitionRelabel

/-- A map on `Fin n` is injective when its first and second consecutive
blocks are injective and their physical images are disjoint. -/
theorem injective_of_blocks {α : Type*} {n b k : ℕ}
    (hsize : b + k = n) (f : Fin n → α)
    (outer : Fin b → α) (inner : Fin k → α)
    (ho : Function.Injective outer) (hi : Function.Injective inner)
    (hd : ∀ i j, outer i ≠ inner j)
    (hfo : ∀ i : Fin b, f ⟨i.val, by omega⟩ = outer i)
    (hfi : ∀ j : Fin k, f ⟨b+j.val, by omega⟩ = inner j) :
    Function.Injective f := by
  intro x y hxy
  by_cases hx : x.val < b
  · let i : Fin b := ⟨x.val,hx⟩
    have hxv : f x = outer i := hfo i
    by_cases hy : y.val < b
    · let j : Fin b := ⟨y.val,hy⟩
      have hyv : f y = outer j := hfo j
      have he := ho (hxv.symm.trans (hxy.trans hyv))
      exact Fin.ext (congrArg (fun z : Fin b => z.val) he)
    · let j : Fin k := ⟨y.val-b,by have := y.isLt; omega⟩
      have hyrepr : (⟨b+j.val,by omega⟩ : Fin n) = y := Fin.ext (by dsimp [j]; omega)
      have hyv : f y = inner j := by rw [← hyrepr]; exact hfi j
      exact (hd i j (hxv.symm.trans (hxy.trans hyv))).elim
  · let i : Fin k := ⟨x.val-b,by have := x.isLt; omega⟩
    have hxrepr : (⟨b+i.val,by omega⟩ : Fin n) = x := Fin.ext (by dsimp [i]; omega)
    have hxv : f x = inner i := by rw [← hxrepr]; exact hfi i
    by_cases hy : y.val < b
    · let j : Fin b := ⟨y.val,hy⟩
      have hyv : f y = outer j := hfo j
      exact (hd j i (hyv.symm.trans (hxy.symm.trans hxv))).elim
    · let j : Fin k := ⟨y.val-b,by have := y.isLt; omega⟩
      have hyrepr : (⟨b+j.val,by omega⟩ : Fin n) = y := Fin.ext (by dsimp [j]; omega)
      have hyv : f y = inner j := by rw [← hyrepr]; exact hfi j
      have he := congrArg Fin.val (hi (hxv.symm.trans (hxy.trans hyv)))
      apply Fin.ext
      dsimp only [i,j] at he
      omega

end DiskCovering.N17.Lower.Geometry.FinitePartitionRelabel

namespace DiskCovering.N17.Lower.Geometry.FiniteBoundaryShift
open DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift (owner)

open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

/-- The actual boundary cut is a permutation of all original owner labels.
The proof is just modular cancellation; no symmetry of the points is used. -/
theorem owner_injective {b : ℕ} (start : Fin b) :
    Function.Injective (fun i : Fin b => owner start i.val) := by
  intro i j he
  have h : (start.val+i.val)%b = (start.val+j.val)%b := congrArg Fin.val he
  have hs := start.isLt
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  by_cases hsi : start.val+i.val < b
  · rw [Nat.mod_eq_of_lt hsi] at h
    by_cases hsj : start.val+j.val < b
    · rw [Nat.mod_eq_of_lt hsj] at h
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    by_cases hsj : start.val+j.val < b
    · rw [Nat.mod_eq_of_lt hsj] at h
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega

end DiskCovering.N17.Lower.Geometry.FiniteBoundaryShift
