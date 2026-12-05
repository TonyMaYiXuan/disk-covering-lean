module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount019Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount019Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount019

theorem checked : Mount019Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount019Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount019
