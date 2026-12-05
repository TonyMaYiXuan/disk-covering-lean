module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount038Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount038Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount038

theorem checked : Mount038Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount038Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount038
