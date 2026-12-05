module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount000Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount000Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount000

theorem checked : Mount000Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount000Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount000
