module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount059Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount059Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount059

theorem checked : Mount059Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount059Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount059
