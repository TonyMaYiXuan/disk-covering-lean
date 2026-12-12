module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fin.Basic
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift

open scoped BigOperators
open Fin.NatCast

abbrev ShellSlot := Fin 11

/-- The edge at the end of sector `j` can move past its next SOO face.
The reference word is cut at an interface that is fixed by the shift. -/
def shiftedAdvance (g : ShellSlot → ℕ) (move : ShellSlot → Bool) (j : ShellSlot) : ℕ :=
  g j + (move j).toNat - (move (j - 1)).toNat

def ownerPrefix (g : ShellSlot → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, g (i : ShellSlot)

private theorem prefix_succ (g : ShellSlot → ℕ) (k : ℕ) :
    ownerPrefix g (k + 1) = ownerPrefix g k + g (k : ShellSlot) :=
  Finset.sum_range_succ _ _

/-- Each original owner prefix changes only by the bit at its last interface. -/
theorem shifted_prefix (g : ShellSlot → ℕ) (move : ShellSlot → Bool)
    (legal : ∀ j, (move (j - 1)).toNat ≤ g j) (fixed : move 10 = false) (k : ℕ) :
    (∑ i ∈ Finset.range k, shiftedAdvance g move (i : ShellSlot)) =
      (∑ i ∈ Finset.range k, g (i : ShellSlot)) + (move ((k : ShellSlot) - 1)).toNat := by
  change ownerPrefix (shiftedAdvance g move) k = ownerPrefix g k + _
  induction k with
  | zero =>
    have last : (0 : ShellSlot) - 1 = 10 := by decide
    simp [ownerPrefix, last, fixed]
  | succ k ih =>
    rw [prefix_succ, prefix_succ, ih, shiftedAdvance]
    have prev : ((k + 1 : ℕ) : ShellSlot) - 1 = (k : ShellSlot) := by
      simp [Nat.cast_add]
    rw [prev]
    have allowed := legal (k : ShellSlot)
    omega

/-- The same SSO edge uses the shifted end of its original sector, and a
SOO face's owner index lies in that sector exactly on the stated half-open interval. -/
theorem shifted_sector (g : ShellSlot → ℕ) (move : ShellSlot → Bool)
    (legal : ∀ j, (move (j - 1)).toNat ≤ g j) (fixed : move 10 = false)
    (j : ShellSlot) :
    ownerPrefix (shiftedAdvance g move) j.val + shiftedAdvance g move j =
        ownerPrefix g j.val + g j + (move j).toNat ∧
      ∀ i : ℕ,
        (∃ t : ℕ, t < shiftedAdvance g move j ∧ ownerPrefix (shiftedAdvance g move) j.val + t = i) ↔
        ownerPrefix g j.val + (move (j - 1)).toNat ≤ i ∧ i < ownerPrefix g j.val + g j + (move j).toNat := by
  have start : ownerPrefix (shiftedAdvance g move) j.val = ownerPrefix g j.val + (move (j - 1)).toNat := by
    simpa only [ownerPrefix, Fin.cast_val_eq_self] using shifted_prefix g move legal fixed j.val
  have stop : ownerPrefix (shiftedAdvance g move) j.val + shiftedAdvance g move j =
      ownerPrefix g j.val + g j + (move j).toNat := by
    rw [start, shiftedAdvance]
    have allowed := legal j
    omega
  refine ⟨stop, fun i => ⟨?_, ?_⟩⟩
  · rintro ⟨t, ht, rfl⟩
    omega
  · intro hi
    exact ⟨i - ownerPrefix (shiftedAdvance g move) j.val, by omega, by omega⟩

/-- At the reference end of a movable sector the next SOO face keeps the same
two owners. Its shell endpoint is the next site for bit zero and the current
site for bit one. Neighboring interfaces are allowed to move simultaneously. -/
theorem shifted_interface (g : ShellSlot → ℕ) (move : ShellSlot → Bool)
    (legal : ∀ j, (move (j - 1)).toNat ≤ g j) (fixed : move 10 = false)
    (j : ShellSlot) (nonWrapping : j.val < 10) (available : 0 < g (j + 1)) :
    let next := if move j then j else j + 1
    ∃ t : ℕ, t < shiftedAdvance g move next ∧
      ownerPrefix (shiftedAdvance g move) next.val + t = ownerPrefix g j.val + g j := by
  dsimp only
  have nextVal : (j + 1).val = j.val + 1 := by
    simp only [Fin.val_add]
    omega
  have nextPrefix : ownerPrefix g (j + 1).val = ownerPrefix g j.val + g j := by
    rw [nextVal, prefix_succ, Fin.cast_val_eq_self]
  have prev : j + 1 - 1 = j := add_sub_cancel_right j 1
  cases bit : move j
  · simp only [Bool.false_eq_true, ite_false]
    apply ((shifted_sector g move legal fixed (j + 1)).2 _).mpr
    rw [nextPrefix, prev, bit]
    simp only [Bool.toNat_false, add_zero]
    omega
  · simp only [ite_true]
    apply ((shifted_sector g move legal fixed j).2 _).mpr
    rw [bit]
    simp only [Bool.toNat_true]
    have allowed := legal j
    omega

end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift
