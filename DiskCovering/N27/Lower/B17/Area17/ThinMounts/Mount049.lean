module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount049Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount049Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount049

theorem checked : Mount049Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount049Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount049
