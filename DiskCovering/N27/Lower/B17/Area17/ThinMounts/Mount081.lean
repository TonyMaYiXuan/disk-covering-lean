module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount081Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount081Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount081

theorem checked : Mount081Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount081Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount081
