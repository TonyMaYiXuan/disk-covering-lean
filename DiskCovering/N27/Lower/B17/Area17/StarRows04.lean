module

public import DiskCovering.N27.Lower.B17.Area17.StarRows04Data
meta import DiskCovering.N27.Lower.B17.Area17.StarRows04Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.StarRows04

theorem verified : StarRows04Data.rows.all Star.accepts=true := by
  rw [← Star.checkRowsOn_eq]
  native_decide

def certified : Star.Bank := Star.checked StarRows04Data.rows verified

end DiskCovering.N27.Classification.Area17.StarRows04
