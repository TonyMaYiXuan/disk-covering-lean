module

public import DiskCovering.Exact.Certificate.IndexedBlocks

@[expose] public section

namespace DiskCovering.Exact.Certificate.IndexedBlocks

/-- Check a decoded block's shape and its original row predicate together. -/
def checkArrayBlock {α : Type*} (accept : α → Bool) (size : Nat)
    (decoded : Option (Array α)) : Bool :=
  match decoded with
  | none => false
  | some rows => rows.size == size && rows.all accept

structure CheckedArrayBlock {α : Type*} (accept : α → Bool) (size : Nat) where
  rows : Array α
  count : rows.size = size
  checked : rows.all accept = true

def CheckedArrayBlock.ofDecoded {α : Type*} {accept : α → Bool} {size : Nat}
    (decoded : Option (Array α)) (h : checkArrayBlock accept size decoded = true) :
    CheckedArrayBlock accept size :=
  match decoded with
  | none => by simp [checkArrayBlock] at h
  | some rows =>
      ⟨rows, beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1, (Bool.and_eq_true_iff.mp h).2⟩

def CheckedArrayBlock.get {α : Type*} {accept : α → Bool} {size : Nat}
    (b : CheckedArrayBlock accept size) (i : Fin size) : α :=
  b.rows[i.val]'(b.count.symm ▸ i.isLt)

theorem CheckedArrayBlock.get_check {α : Type*} {accept : α → Bool} {size : Nat}
    (b : CheckedArrayBlock accept size) (i : Fin size) : accept (b.get i) = true :=
  Array.all_eq_true.mp b.checked i.val (b.count.symm ▸ i.isLt)

def concatArrays {α : Type*} (blocks : List (Array α)) : Array α :=
  blocks.foldl (· ++ ·) #[]

/-- Count ordered array blocks using their certified sizes, without unfolding the rows. -/
theorem concatSizedArrays_size {α : Type*}
    (blocks : List (Σ n : Nat, {rows : Array α // rows.size = n})) :
    (concatArrays (blocks.map fun b => b.2.val)).size = (blocks.map Sigma.fst).sum := by
  have fold_size (bs : List (Σ n : Nat, {rows : Array α // rows.size = n}))
      (acc : Array α) :
      ((bs.map fun b => b.2.val).foldl (· ++ ·) acc).size =
        acc.size + (bs.map Sigma.fst).sum := by
    induction bs generalizing acc with
    | nil => simp
    | cons b rest ih =>
      simp only [List.map_cons, List.foldl_cons, ih, Array.size_append, b.2.property,
        List.sum_cons, Nat.add_assoc]
  simpa only [concatArrays, Array.size_empty, Nat.zero_add] using fold_size blocks #[]

theorem concatArrays_checked {α : Type*} (accept : α → Bool)
    (blocks : List {rows : Array α // rows.all accept = true}) :
    (concatArrays (blocks.map Subtype.val)).all accept = true := by
  have fold_checked (acc : Array α) (h : acc.all accept = true) :
      ((blocks.map Subtype.val).foldl (· ++ ·) acc).all accept = true := by
    induction blocks generalizing acc with
    | nil => exact h
    | cons block rest ih =>
      apply ih
      simp only [Array.all_append, h, block.property, Bool.and_self]
  exact fold_checked #[] (by simp)

end DiskCovering.Exact.Certificate.IndexedBlocks
