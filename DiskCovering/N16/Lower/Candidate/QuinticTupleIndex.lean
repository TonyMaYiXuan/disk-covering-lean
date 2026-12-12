module

public import DiskCovering.N16.Lower.Candidate.QuinticBernsteinIndex
public import DiskCovering.N16.Lower.Candidate.Semantics
public import Mathlib.Data.Sym.Card
public import DiskCovering.N16.Lower.Candidate.QuinticMatrixBinding

@[expose] public section

/-! Actual index cardinality for the quintic Bernstein coefficient table.
This binds the mathematical index type to the 4,368 rows emitted by the
candidate generator; it does not assert any coefficient values or matrix
positivity. -/

namespace DiskCovering.N16.Lower.Candidate

open DiskCovering.N16.Root

abbrev BernsteinIndex :=
  Certificate.SimplexIndex (Fin 12) 5

theorem bernstein_index_count_actual :
    Fintype.card BernsteinIndex = 4368 := by
  change Fintype.card (↥((Finset.univ : Finset (Fin 12)).sym 5)) = 4368
  rw [Fintype.card_coe]
  simp only [Finset.sym_univ, Finset.card_univ]
  rw [Sym.card_sym_eq_choose]
  norm_num [Nat.choose]

end DiskCovering.N16.Lower.Candidate

/-! Unordered five-tuple indexing and mask counts, independent of the
2278-mode phase and Taylor analysis. Scalar rod bounds share these same
4368 rows without importing the global curvature proof. -/

namespace DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding

open DiskCovering.N16.Root

noncomputable section
open scoped BigOperators
open DiskCovering.N16.Lower.Candidate.QuinticBernsteinIndex
open DiskCovering.N16.Lower.Candidate.QuinticMatrixBinding
open DiskCovering.N16.Lower.Candidate.QuinticData
open Root DiskCovering.N16.Lower.Classification

abbrev TupleIndex := Fin 5
abbrev BernsteinIndex := DiskCovering.N16.Lower.Candidate.BernsteinIndex

def rowSym (row : TupleIndex → AnchorIndex) : Sym AnchorIndex 5 :=
  Sym.ofVector ⟨List.ofFn row, by simp⟩

def rowSymIndex (row : TupleIndex → AnchorIndex) : BernsteinIndex :=
  ⟨rowSym row, by
    change rowSym row ∈ (Finset.univ : Finset AnchorIndex).sym 5
    rw [Finset.mem_sym_iff]
    intro a ha
    exact Finset.mem_univ a
  ⟩

theorem rowSym_coe (row : TupleIndex → AnchorIndex) :
    (rowSym row : Multiset AnchorIndex) = List.ofFn row := by
  change (Sym.ofVector ⟨List.ofFn row, by simp⟩ : Multiset AnchorIndex) =
    List.ofFn row
  rfl

theorem actual_row_mono (b : BlockIndex) (i j : TupleIndex)
    (hij : i.val < j.val) : actualRow b i ≤ actualRow b j := by
  apply Fin.le_iff_val_le_val.mpr
  have h := actual_index_mono b i j hij
  simpa [actualRow, Fin.ofNat, Nat.mod_eq_of_lt (actual_index_lt b i),
    Nat.mod_eq_of_lt (actual_index_lt b j)] using h

theorem actual_row_sorted (b : BlockIndex) :
    (List.ofFn (actualRow b)).SortedLE := by
  rw [List.sortedLE_ofFn_iff]
  intro i j hij
  by_cases h : i = j
  · simp [h]
  · exact actual_row_mono b i j (by omega)

def actualBernstein (b : BlockIndex) : BernsteinIndex :=
  rowSymIndex (actualRow b)

theorem actualBernstein_injective : Function.Injective actualBernstein := by
  intro b c hbc
  have hsym : rowSym (actualRow b) = rowSym (actualRow c) := by
    exact congrArg (fun s : BernsteinIndex => s.1) hbc
  have hcoe : (List.ofFn (actualRow b) : Multiset AnchorIndex) =
      List.ofFn (actualRow c) := by
    calc
      (List.ofFn (actualRow b) : Multiset AnchorIndex) = rowSym (actualRow b) :=
        (rowSym_coe (actualRow b)).symm
      _ = rowSym (actualRow c) :=
        congrArg (fun s : Sym AnchorIndex 5 => (s : Multiset AnchorIndex)) hsym
      _ = List.ofFn (actualRow c) := rowSym_coe (actualRow c)
  have hperm : List.Perm (List.ofFn (actualRow b))
      (List.ofFn (actualRow c)) :=
    Multiset.coe_eq_coe.mp hcoe
  have hlist : List.ofFn (actualRow b) = List.ofFn (actualRow c) :=
    hperm.eq_of_sortedLE (actual_row_sorted b) (actual_row_sorted c)
  have hrow : actualRow b = actualRow c := List.ofFn_injective hlist
  calc
    b = blockIndex (actualRow b) := (actual_index_binding b).symm
    _ = blockIndex (actualRow c) := by rw [hrow]
    _ = c := actual_index_binding c

theorem actualBernstein_surjective : Function.Surjective actualBernstein := by
  have hcard : Fintype.card BlockIndex = Fintype.card BernsteinIndex := by
    calc
      Fintype.card BlockIndex = 4368 := by simp
      _ = Fintype.card BernsteinIndex :=
        DiskCovering.N16.Lower.Candidate.bernstein_index_count_actual.symm
  have hbij : Function.Bijective actualBernstein :=
    (Fintype.bijective_iff_injective_and_card actualBernstein).2
      ⟨actualBernstein_injective, hcard⟩
  exact hbij.2

noncomputable def blockOf (s : BernsteinIndex) : BlockIndex :=
  Classical.choose (actualBernstein_surjective s)

theorem actualBernstein_blockOf (s : BernsteinIndex) :
    actualBernstein (blockOf s) = s :=
  Classical.choose_spec (actualBernstein_surjective s)

def maskHit (mask : Nat) (a : AnchorIndex) : Nat :=
  if (mask / 2^a.val) % 2 = 1 then 1 else 0

def maskCountList (mask : Nat) (xs : List AnchorIndex) : Nat :=
  xs.foldl (fun total a => total + maskHit mask a) 0

theorem maskCount_eq_list (mask : Nat) (row : TupleIndex → AnchorIndex) :
    maskCount mask (fun t => (row t).val) =
      maskCountList mask (List.ofFn row) := by
  simp [maskCount, maskCountList, maskHit, List.finRange,
    List.foldl]

theorem maskCount_perm {mask : Nat}
    {row₁ row₂ : TupleIndex → AnchorIndex}
    (hperm : List.Perm (List.ofFn row₁) (List.ofFn row₂)) :
    maskCount mask (fun t => (row₁ t).val) =
      maskCount mask (fun t => (row₂ t).val) := by
  rw [maskCount_eq_list, maskCount_eq_list]
  let f : Nat → AnchorIndex → Nat := fun total a => total + maskHit mask a
  let : RightCommutative f := ⟨by
    intro x y z
    simp [f, add_assoc, add_comm, add_left_comm]⟩
  exact hperm.foldl_eq (f := f) 0

theorem actualRow_val (b : BlockIndex) (k : TupleIndex) :
    (actualRow b k).val = indexAt b k := by
  simp [actualRow, Fin.ofNat, Nat.mod_eq_of_lt (actual_index_lt b k)]

theorem blockOf_maskCount (mask : Nat) (row : TupleIndex → AnchorIndex) :
    maskCount mask (indexAt (blockOf (rowSymIndex row))) =
      maskCount mask (fun t => (row t).val) := by
  let b := blockOf (rowSymIndex row)
  have hsym : rowSym (actualRow b) = rowSym row := by
    exact congrArg (fun s : BernsteinIndex => s.1)
      (actualBernstein_blockOf (rowSymIndex row))
  have hcoe : (List.ofFn (actualRow b) : Multiset AnchorIndex) =
      List.ofFn row := by
    calc
      (List.ofFn (actualRow b) : Multiset AnchorIndex) = rowSym (actualRow b) :=
        (rowSym_coe (actualRow b)).symm
      _ = rowSym row := congrArg (fun s : Sym AnchorIndex 5 =>
        (s : Multiset AnchorIndex)) hsym
      _ = List.ofFn row := rowSym_coe row
  have hperm : List.Perm (List.ofFn (actualRow b)) (List.ofFn row) :=
    Multiset.coe_eq_coe.mp hcoe
  have hmc := maskCount_perm (mask := mask) hperm
  have hrow : (fun t => (actualRow b t).val) = indexAt b := by
    funext t
    exact actualRow_val b t
  calc
    maskCount mask (indexAt b) =
        maskCount mask (fun t => (actualRow b t).val) := by rw [hrow]
    _ = maskCount mask (fun t => (row t).val) := hmc

end
end DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding
