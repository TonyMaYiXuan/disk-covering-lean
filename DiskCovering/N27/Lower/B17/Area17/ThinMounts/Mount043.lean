module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount043Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount043Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount043

theorem checked : Mount043Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount043Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount043
