module

public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreRows
public import DiskCovering.Exact.Certificate.FiniteBitset
public import Std.Data.HashMap

@[expose] public section

/-! Physical edge membership masks for each shared shell, in its original completion numbering. -/
namespace DiskCovering.N27.Classification.B15TenSharedCore
open Exact.TwoDeepGraph

theorem full_bit (r : CoreRow) (h : r.check = true) (i : Fin r.count) :
    r.full.testBit i.val = true :=
  (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i (List.mem_finRange i))).1

theorem edge_bit (r : CoreRow) (h : r.check = true) (i : Fin r.count) (a b : Fin 12) :
    (r.edge a b).testBit i.val = (r.graph i).adj a b :=
  (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i (List.mem_finRange i))).2 a b

abbrev Checked := {r : CoreRow // r.check = true}

def registry : Std.HashMap Nat Checked := rows.foldl (fun m r => m.insert r.val.key r) {}

/-- Intersect variable-length physical requirements, with an explicit finite universe. -/
def meet (full : Nat) (xs : List Nat) : Nat := xs.foldr (· &&& ·) full

theorem meet_bit {full pos : Nat} (xs : List Nat) (h : full.testBit pos = true) :
    (meet full xs).testBit pos = true ↔ ∀ v ∈ xs, v.testBit pos = true := by
  induction xs with
  | nil => simp [meet,h]
  | cons a xs ih =>
      change (a &&& meet full xs).testBit pos = true ↔ _
      rw [Nat.testBit_and,Bool.and_eq_true,ih]
      simp

end DiskCovering.N27.Classification.B15TenSharedCore
