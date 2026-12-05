module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount006Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount006Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount006

theorem checked : Mount006Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount006Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount006
