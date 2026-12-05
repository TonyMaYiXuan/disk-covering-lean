module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount034Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount034Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount034

theorem checked : Mount034Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount034Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount034
