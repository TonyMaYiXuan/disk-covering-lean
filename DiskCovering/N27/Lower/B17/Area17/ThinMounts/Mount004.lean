module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount004Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount004Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount004

theorem checked : Mount004Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount004Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount004
