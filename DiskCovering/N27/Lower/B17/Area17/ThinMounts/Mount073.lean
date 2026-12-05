module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount073Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount073Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount073

theorem checked : Mount073Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount073Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount073
