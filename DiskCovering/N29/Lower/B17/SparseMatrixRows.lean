module

public import DiskCovering.N29.Lower.B17.SparseMatrix
meta import DiskCovering.N29.Lower.B17.SparseMatrix

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.SparseFull

/-- Every retained source row supplies the same physical lower bound as its
rod prices, anchor cycle, owner cycle and unit-norm prices. -/
theorem matrix_rows : sourceRows.toList.all (fun row => retired.contains row.key || DiskCovering.N29.Lower.B17.B17Unit22.SparseMatrix.check row) = true := by
  native_decide

end DiskCovering.N29.Lower.B17.B17Unit22.SparseFull
