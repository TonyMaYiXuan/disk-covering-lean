module

public import DiskCovering.N27.Lower.B17.Area17.TangentRows00Data
meta import DiskCovering.N27.Lower.B17.Area17.TangentRows00Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.TangentRows00

theorem verified : TangentRows00Data.rows.all Tangent.accepts=true := by
  rw [← Tangent.checkRowsOn_eq]
  native_decide

def certified : Tangent.Checked := Tangent.checked TangentRows00Data.rows verified

end DiskCovering.N27.Classification.Area17.TangentRows00
