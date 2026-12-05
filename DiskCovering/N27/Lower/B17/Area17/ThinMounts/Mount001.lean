module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount001Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount001Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount001

theorem checked : Mount001Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount001Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount001
