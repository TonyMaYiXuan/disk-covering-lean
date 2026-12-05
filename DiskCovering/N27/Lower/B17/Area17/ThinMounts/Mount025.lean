module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount025Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount025Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount025

theorem checked : Mount025Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount025Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount025
