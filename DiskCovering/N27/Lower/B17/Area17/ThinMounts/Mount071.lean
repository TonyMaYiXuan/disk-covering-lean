module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount071Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount071Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount071

theorem checked : Mount071Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount071Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount071
