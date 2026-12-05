module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount028Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount028Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount028

theorem checked : Mount028Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount028Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount028
