module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount020Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount020Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount020

theorem checked : Mount020Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount020Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount020
