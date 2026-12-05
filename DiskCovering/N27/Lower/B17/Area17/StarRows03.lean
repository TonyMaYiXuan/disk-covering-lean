module

public import DiskCovering.N27.Lower.B17.Area17.StarRows03Data
meta import DiskCovering.N27.Lower.B17.Area17.StarRows03Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.StarRows03

theorem verified : StarRows03Data.rows.all Star.accepts=true := by
  rw [← Star.checkRowsOn_eq]
  native_decide

def certified : Star.Bank := Star.checked StarRows03Data.rows verified

end DiskCovering.N27.Classification.Area17.StarRows03
