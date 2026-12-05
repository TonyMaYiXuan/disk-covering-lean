module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount072Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount072Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount072

theorem checked : Mount072Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount072Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount072
