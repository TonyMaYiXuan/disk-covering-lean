module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount070Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount070Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount070

theorem checked : Mount070Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount070Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount070
