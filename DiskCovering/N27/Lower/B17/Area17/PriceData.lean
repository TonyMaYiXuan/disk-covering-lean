module

public import DiskCovering.N27.Lower.B17.Area17.Rows
public import DiskCovering.N27.Lower.B17.Area.Block000

@[expose] public section

namespace DiskCovering.N27.Classification.Area17

open Area

def systems : Array (Nat × Hermitian.System 80) := Signed17.Block000.certified.val.toArray

def checkEntry (p : Priced) : Option (Nat × Hermitian.System 80) → Bool
  | some (k, s) => decide (k = p.key ∧ p.Cheap s)
  | none => false

theorem checkEntry_spec (p : Priced) (x : Option (Nat × Hermitian.System 80))
    (h : checkEntry p x = true) : ∃ k s, x = some (k, s) ∧ k = p.key ∧ p.Cheap s := by
  cases x with
  | none => cases h
  | some e => exact ⟨e.1, e.2, rfl, of_decide_eq_true h⟩

def accepted (p : Priced) : Bool :=
  checkEntry p systems[p.key]?

end DiskCovering.N27.Classification.Area17
