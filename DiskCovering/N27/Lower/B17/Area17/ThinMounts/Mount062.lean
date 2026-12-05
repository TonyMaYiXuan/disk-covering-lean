module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount062Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount062Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount062

theorem checked : Mount062Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount062Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount062
