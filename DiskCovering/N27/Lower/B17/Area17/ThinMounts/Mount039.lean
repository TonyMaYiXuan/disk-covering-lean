module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount039Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount039Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount039

theorem checked : Mount039Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount039Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount039
