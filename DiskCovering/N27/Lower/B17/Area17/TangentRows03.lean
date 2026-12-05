module

public import DiskCovering.N27.Lower.B17.Area17.TangentRows03Data
meta import DiskCovering.N27.Lower.B17.Area17.TangentRows03Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.TangentRows03

theorem verified : TangentRows03Data.rows.all Tangent.accepts=true := by
  rw [← Tangent.checkRowsOn_eq]
  native_decide

def certified : Tangent.Checked := Tangent.checked TangentRows03Data.rows verified

end DiskCovering.N27.Classification.Area17.TangentRows03
