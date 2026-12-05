module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount002Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount002Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount002

theorem checked : Mount002Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount002Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount002
