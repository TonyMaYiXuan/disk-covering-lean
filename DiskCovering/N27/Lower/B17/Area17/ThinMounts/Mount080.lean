module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount080Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount080Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount080

theorem checked : Mount080Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount080Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount080
