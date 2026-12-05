module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount076Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount076Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount076

theorem checked : Mount076Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount076Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount076
