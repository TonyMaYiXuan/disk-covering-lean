module

public import DiskCovering.N27.Lower.B17.Area17.StarRows01Data
meta import DiskCovering.N27.Lower.B17.Area17.StarRows01Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.StarRows01

theorem verified : StarRows01Data.rows.all Star.accepts=true := by
  rw [← Star.checkRowsOn_eq]
  native_decide

def certified : Star.Bank := Star.checked StarRows01Data.rows verified

end DiskCovering.N27.Classification.Area17.StarRows01
