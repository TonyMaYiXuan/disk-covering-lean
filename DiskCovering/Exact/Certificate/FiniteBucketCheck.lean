module

public import Mathlib.Data.List.FinRange

@[expose] public section

/-! A finite Boolean check can be checked in independent, exhaustive blocks. -/
namespace DiskCovering.Exact.Certificate.FiniteBucketCheck

def check {α : Type} {n : ℕ} (items : List α) (bucket : α → Fin n)
    (accept : α → Bool) (block : Fin n) : Bool :=
  items.all fun x => if bucket x = block then accept x else true

/-- No item is lost or duplicated semantically: all blocks are equivalent to
the original check, for any item list, bucket assignment and acceptance test. -/
theorem check_all {α : Type} {n : ℕ} (items : List α) (bucket : α → Fin n)
    (accept : α → Bool) :
    (List.finRange n).all (check items bucket accept) = items.all accept := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_finRange, true_implies, check]
  constructor
  · intro h x hx
    simpa using h (bucket x) x hx
  · intro h s x hx
    split
    · exact h x hx
    · rfl

theorem all_of_blocks {α : Type} {n : ℕ} {items : List α} {bucket : α → Fin n}
    {accept : α → Bool} (checked : ∀ block, check items bucket accept block = true) :
    items.all accept = true := by
  rw [← check_all items bucket accept]
  exact List.all_eq_true.mpr (fun block _ => checked block)

theorem item_of_blocks {α : Type} {n : ℕ} {items : List α} {bucket : α → Fin n}
    {accept : α → Bool} (checked : ∀ block, check items bucket accept block = true)
    {item : α} (mem : item ∈ items) : accept item = true :=
  List.all_eq_true.mp (all_of_blocks checked) item mem

end DiskCovering.Exact.Certificate.FiniteBucketCheck
