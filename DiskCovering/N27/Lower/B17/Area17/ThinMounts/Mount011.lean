module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount011Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount011Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount011

theorem checked : Mount011Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount011Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount011
