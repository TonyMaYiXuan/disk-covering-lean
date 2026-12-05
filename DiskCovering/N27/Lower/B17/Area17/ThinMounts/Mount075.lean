module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount075Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount075Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount075

theorem checked : Mount075Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount075Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount075
