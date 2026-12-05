module

public import DiskCovering.N27.Lower.B17.Area17.TangentRows02Data
meta import DiskCovering.N27.Lower.B17.Area17.TangentRows02Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.TangentRows02

theorem verified : TangentRows02Data.rows.all Tangent.accepts=true := by
  rw [← Tangent.checkRowsOn_eq]
  native_decide

def certified : Tangent.Checked := Tangent.checked TangentRows02Data.rows verified

end DiskCovering.N27.Classification.Area17.TangentRows02
