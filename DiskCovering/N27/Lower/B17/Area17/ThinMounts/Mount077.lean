module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount077Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount077Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount077

theorem checked : Mount077Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount077Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount077
