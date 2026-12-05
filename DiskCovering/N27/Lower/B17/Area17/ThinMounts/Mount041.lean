module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount041Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount041Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount041

theorem checked : Mount041Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount041Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount041
