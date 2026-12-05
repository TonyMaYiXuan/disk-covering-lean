module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount046Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount046Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount046

theorem checked : Mount046Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount046Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount046
