module

public import DiskCovering.N27.Lower.B17.Area17.Check
meta import DiskCovering.N27.Lower.B17.Area17.Check
public import DiskCovering.N27.Lower.B17.Area17.Thin00Data
meta import DiskCovering.N27.Lower.B17.Area17.Thin00Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.Thin00

theorem checked : Thin00Data.rows.all accepted = true := by native_decide

def certified : Shapes := ofChecked Thin00Data.rows checked

end DiskCovering.N27.Classification.Area17.Thin00
