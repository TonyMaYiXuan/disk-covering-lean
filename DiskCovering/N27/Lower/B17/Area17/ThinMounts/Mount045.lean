module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount045Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount045Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount045

theorem checked : Mount045Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount045Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount045
