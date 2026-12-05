module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount023Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount023Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount023

theorem checked : Mount023Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount023Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount023
