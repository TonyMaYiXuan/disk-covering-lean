module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount010Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount010Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount010

theorem checked : Mount010Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount010Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount010
