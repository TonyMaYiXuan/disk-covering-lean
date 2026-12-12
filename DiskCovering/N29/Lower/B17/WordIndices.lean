module

public import Std.Data.HashSet.Lemmas

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22

universe u

/-- A precomputed index set identifies records at the same original word addresses. -/
theorem contains_index {α : Type u} (index : α → Nat) (rows : List α) (i : Nat) :
    (Std.HashSet.ofList (rows.map index)).contains i =
      rows.any (fun row => decide (index row=i)) := by
  rw [Std.HashSet.contains_ofList,List.contains_map]
  congr 1
  funext row
  apply Bool.eq_iff_iff.mpr
  simpa only [beq_iff_eq,decide_eq_true_eq] using (eq_comm : i=index row ↔ index row=i)

end DiskCovering.N29.Lower.B17.B17Unit22
