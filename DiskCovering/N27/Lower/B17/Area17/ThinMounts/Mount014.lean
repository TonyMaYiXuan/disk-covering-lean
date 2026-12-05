module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount014Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount014Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount014

theorem checked : Mount014Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount014Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount014
