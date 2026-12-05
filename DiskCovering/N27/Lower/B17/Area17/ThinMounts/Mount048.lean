module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount048Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount048Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount048

theorem checked : Mount048Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount048Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount048
