module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount057Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount057Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount057

theorem checked : Mount057Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount057Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount057
