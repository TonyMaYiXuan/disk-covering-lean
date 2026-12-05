module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount021Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount021Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount021

theorem checked : Mount021Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount021Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount021
