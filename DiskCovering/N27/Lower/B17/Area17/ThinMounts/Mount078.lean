module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount078Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount078Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount078

theorem checked : Mount078Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount078Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount078
