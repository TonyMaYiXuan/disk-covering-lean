module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount015Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount015Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount015

theorem checked : Mount015Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount015Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount015
