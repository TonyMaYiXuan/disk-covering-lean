module

public import DiskCovering.N24.Root.Validation
meta import DiskCovering.N24.Root.Validation

@[expose] public section

namespace DiskCovering.N24.Root

/-- Test every original row at its original index. -/
@[irreducible] def checkRows : Bool := (List.finRange 42).all (fun i => decide (checkedRow i))

theorem actual_rows : checkRows = true := by native_decide

theorem all_rows (i : Fin 42) : checkedRow i := by
  have rows := actual_rows
  unfold checkRows at rows
  apply of_decide_eq_true
  exact List.all_eq_true.mp rows i (List.mem_finRange i)

end DiskCovering.N24.Root
