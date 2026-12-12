module

public import Mathlib.Data.List.Basic

@[expose] public section

namespace DiskCovering.N19.Lower.Exact.IndexedBlocks

/-- Check two lists in their original order, rejecting either length mismatch. -/
def checkPairs {α β : Type*} (accept : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | row :: rows, cert :: certs => accept row cert && checkPairs accept rows certs
  | _, _ => false

theorem checkPairs_append {α β : Type*} {accept : α → β → Bool}
    {rows₁ rows₂ : List α} {certs₁ certs₂ : List β}
    (h₁ : checkPairs accept rows₁ certs₁ = true)
    (h₂ : checkPairs accept rows₂ certs₂ = true) :
    checkPairs accept (rows₁ ++ rows₂) (certs₁ ++ certs₂) = true := by
  induction rows₁ generalizing certs₁ with
  | nil => cases certs₁ <;> simp_all [checkPairs]
  | cons row rows ih =>
    cases certs₁ with
    | nil => simp [checkPairs] at h₁
    | cons cert certs =>
      obtain ⟨hrow, hrest⟩ := Bool.and_eq_true_iff.mp h₁
      exact Bool.and_eq_true_iff.mpr ⟨hrow, ih hrest⟩

structure CheckedPairBlock {α β : Type*} (accept : α → β → Bool) where
  rows : List α
  certs : List β
  checked : checkPairs accept rows certs = true

theorem checkPairs_flatten {α β : Type*} {accept : α → β → Bool}
    (blocks : List (CheckedPairBlock accept)) :
    checkPairs accept (blocks.map CheckedPairBlock.rows).flatten
      (blocks.map CheckedPairBlock.certs).flatten = true := by
  induction blocks with
  | nil => rfl
  | cons block rest ih => exact checkPairs_append block.checked ih

theorem checkPairs_length {α β : Type*} {accept : α → β → Bool}
    {rows : List α} {certs : List β} (h : checkPairs accept rows certs = true) :
    rows.length = certs.length := by
  induction rows generalizing certs with
  | nil => cases certs <;> simp_all [checkPairs]
  | cons row rows ih =>
    cases certs with
    | nil => simp [checkPairs] at h
    | cons cert certs => exact congrArg Nat.succ (ih (Bool.and_eq_true_iff.mp h).2)

theorem exists_of_checkPairs {α β : Type*} {accept : α → β → Bool}
    {rows : List α} {certs : List β} (h : checkPairs accept rows certs = true)
    {row : α} (member : row ∈ rows) : ∃ cert, accept row cert = true := by
  induction rows generalizing certs with
  | nil => simp at member
  | cons head rows ih =>
    cases certs with
    | nil => simp [checkPairs] at h
    | cons cert certs =>
      obtain ⟨hhead, hrest⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨cert, hhead⟩
      · exact ih hrest member

/-- Split off the requested prefixes, leaving the remaining rows as the final block. -/
def splitRows {α : Type*} (rows : List α) : List Nat → List (List α)
  | [] => [rows]
  | width :: widths => rows.take width :: splitRows (rows.drop width) widths

theorem flatten_splitRows {α : Type*} (rows : List α) (widths : List Nat) :
    (splitRows rows widths).flatten = rows := by
  induction widths generalizing rows with
  | nil => simp [splitRows]
  | cons width rest ih =>
    simp only [splitRows, List.flatten_cons, ih, List.take_append_drop]

end DiskCovering.N19.Lower.Exact.IndexedBlocks
