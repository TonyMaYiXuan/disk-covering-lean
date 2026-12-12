module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

/-! A finite membership index with an elementary soundness boundary.
Every stored element retains its membership in the original finite set.
Sorting and binary search may only cause a failed check: an accepted
query is compared with the actual stored element before its membership
proof is returned.  No injectivity of the integer search key is needed. -/
namespace DiskCovering.Exact.Certificate.FinsetMembershipIndex

/-- Build a computable index from the original bounded family, with each
entry still certified to belong to the finite set of those rows. -/
def ofFin {α : Type*} [DecidableEq α] {n : ℕ} (rows : Fin n → α)
    (key : α → ℕ) : Array {x // x ∈ Finset.univ.image rows} :=
  (Array.ofFn fun i => ⟨rows i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩).qsort
    (fun a b => decide (key a.val < key b.val))

/-- Build a computable index from an explicit list whose elements are certified
to belong to `S`. -/
def ofList {α : Type*} {S : Finset α} (rows : List α)
    (hsub : ∀ x ∈ rows, x ∈ S) (key : α → ℕ) : Array {x // x ∈ S} :=
  (rows.attach.map fun x => ⟨x.val, hsub x.val x.property⟩).toArray.qsort
    (fun a b => decide (key a.val < key b.val))

def search {α : Type*} (key : α → ℕ) (items : Array α) (value : ℕ) :
    ℕ → ℕ → ℕ → ℕ
  | 0,lo,_ => lo
  | fuel+1,lo,hi =>
      if lo < hi then
        let mid := (lo+hi)/2
        if h : mid < items.size then
          if key items[mid] < value then search key items value fuel (mid+1) hi
          else search key items value fuel lo mid
        else lo
      else lo

def contains {α : Type*} [DecidableEq α] {S : Finset α}
    (key : α → ℕ) (items : Array {x // x∈S}) (x : α) : Bool :=
  let i := search (fun y => key y.val) items (key x) (items.size+1) 0 items.size
  if h : i < items.size then decide (items[i].val=x) else false

theorem contains_mem {α : Type*} [DecidableEq α] {S : Finset α}
    (key : α → ℕ) (items : Array {x // x∈S}) (x : α)
    (h : contains key items x=true) : x∈S := by
  let i := search (fun y => key y.val) items (key x) (items.size + 1) 0 items.size
  change (if hi : i < items.size then decide ((items[i]'hi).val = x) else false) = true at h
  by_cases hi : i < items.size
  · rw [dite_eq_left hi] at h
    have he : (items[i]'hi).val = x := of_decide_eq_true h
    rw [← he]
    exact (items[i]'hi).property
  · simp [hi] at h

end DiskCovering.Exact.Certificate.FinsetMembershipIndex
