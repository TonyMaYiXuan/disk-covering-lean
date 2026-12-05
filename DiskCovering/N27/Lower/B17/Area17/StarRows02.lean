module

public import DiskCovering.N27.Lower.B17.Area17.StarRows02Data
meta import DiskCovering.N27.Lower.B17.Area17.StarRows02Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.StarRows02

theorem verified : StarRows02Data.rows.all Star.accepts=true := by
  rw [← Star.checkRowsOn_eq]
  native_decide

def certified : Star.Bank := Star.checked StarRows02Data.rows verified

end DiskCovering.N27.Classification.Area17.StarRows02
