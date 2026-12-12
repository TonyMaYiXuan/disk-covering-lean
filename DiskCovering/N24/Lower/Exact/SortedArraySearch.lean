module

public import Init.Data.Array.Basic
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace DiskCovering.N24.Lower.Exact.SortedArraySearch

def searchRange {α : Type} (lt : α → α → Bool) (xs : Array α) (key : α) :
    (lo : Fin (xs.size + 1)) → (hi : Fin xs.size) → lo.val ≤ hi.val → Option α
  | lo, hi, _ =>
    let mid := (lo.val + hi.val) / 2
    let item := xs[mid]
    if lt item key then
      if next : mid + 1 ≤ hi.val then
        searchRange lt xs key ⟨mid + 1, by omega⟩ hi next
      else none
    else if lt key item then
      if stop : mid = 0 ∨ mid - 1 < lo.val then none
      else searchRange lt xs key lo ⟨mid - 1, by omega⟩ (by simp; omega)
    else some item
termination_by lo hi => hi.val - lo.val

/-- Search a sorted array using its strict key comparison. -/
def search {α : Type} (xs : Array α) (key : α) (lt : α → α → Bool) : Option α :=
  if nonempty : 0 < xs.size then
    searchRange lt xs key ⟨0, by omega⟩ ⟨xs.size - 1, by omega⟩ (Nat.zero_le _)
  else none

end DiskCovering.N24.Lower.Exact.SortedArraySearch
