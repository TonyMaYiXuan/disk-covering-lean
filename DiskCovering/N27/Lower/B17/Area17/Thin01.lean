module

public import DiskCovering.N27.Lower.B17.Area17.Check
meta import DiskCovering.N27.Lower.B17.Area17.Check
public import DiskCovering.N27.Lower.B17.Area17.Thin01Data
meta import DiskCovering.N27.Lower.B17.Area17.Thin01Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.Thin01

theorem checked : Thin01Data.rows.all accepted = true := by native_decide

def certified : Shapes := ofChecked Thin01Data.rows checked

end DiskCovering.N27.Classification.Area17.Thin01
