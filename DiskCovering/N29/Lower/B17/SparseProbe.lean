module

public import DiskCovering.N29.Lower.B17.SparseMatrix
public import DiskCovering.N29.Lower.B17.SparsePaths
meta import DiskCovering.N29.Lower.B17.SparseMatrix
meta import DiskCovering.N29.Lower.B17.SparsePaths

@[expose] public section

/-! The first retained donor matrix, including all original words of its own
rectangle. This target can be profiled without evaluating the remaining rows. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.SparseProbe

theorem row9_matrix : DiskCovering.N29.Lower.B17.B17Unit22.SparseMatrix.check sourceRows[9]! = true := by native_decide
theorem row9_rectangle : DiskCovering.N29.Lower.B17.B17Unit22.SparsePaths.rectangleCheck sourceRows[9]! = true := by native_decide

end DiskCovering.N29.Lower.B17.B17Unit22.SparseProbe
