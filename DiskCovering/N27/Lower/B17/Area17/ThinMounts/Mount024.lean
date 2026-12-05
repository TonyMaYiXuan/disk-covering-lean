module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount024Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount024Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount024

theorem checked : Mount024Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount024Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount024
