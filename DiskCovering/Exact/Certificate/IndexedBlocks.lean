module

public import Mathlib.Data.List.Basic

@[expose] public section

/-! Finite tables assembled from independently checked, ordered blocks. -/
namespace DiskCovering.Exact.Certificate.IndexedBlocks

universe u

/-- A block supplies its own index bound and reads only the requested row. -/
structure Block (α : Type u) where
  size : Nat
  get : Fin size → α

def Block.All {α : Type u} (b : Block α) (p : α → Prop) : Prop :=
  ∀ i, p (b.get i)

def Block.append {α : Type u} (left right : Block α) : Block α :=
  ⟨left.size + right.size, Fin.addCases left.get right.get⟩

theorem Block.all_append {α : Type u} {p : α → Prop} {left right : Block α}
    (hl : left.All p) (hr : right.All p) : (left.append right).All p := by
  intro i
  refine Fin.addCases (motive := fun j => p ((left.append right).get j)) ?_ ?_ i
  · intro j
    simpa only [Block.append, Fin.addCases_left] using hl j
  · intro j
    simpa only [Block.append, Fin.addCases_right] using hr j

/-- A checked table can use a balanced append tree so lookup and proof
reduction have logarithmic depth in the number of blocks. -/
abbrev Checked {α : Type u} (p : α → Prop) := {b : Block α // b.All p}

/-- Package an abstract lookup and its proof before instantiating packed data. -/
def ofRows {α : Type u} {size : Nat} (p : α → Prop) (get : Fin size → α)
    (checked : ∀ i, p (get i)) : Checked p :=
  ⟨⟨size, get⟩, checked⟩

def appendChecked {α : Type u} {p : α → Prop} (left right : Checked p) : Checked p :=
  ⟨left.val.append right.val, Block.all_append left.property right.property⟩

def concat {α : Type u} : List (Block α) → Block α
  | [] => ⟨0, Fin.elim0⟩
  | b :: bs => b.append (concat bs)

/-- The same ordered lookup transports any row-wise property proved in the blocks. -/
theorem all_concat {α : Type u} {p : α → Prop} {bs : List (Block α)}
    (h : bs.Forall (fun b => b.All p)) : (concat bs).All p := by
  rw [List.forall_iff_forall_mem] at h
  induction bs with
  | nil =>
      intro i
      exact i.elim0
  | cons b bs ih =>
      exact Block.all_append (h b List.mem_cons_self)
        (ih fun c hc => h c (List.mem_cons_of_mem _ hc))

end DiskCovering.Exact.Certificate.IndexedBlocks
