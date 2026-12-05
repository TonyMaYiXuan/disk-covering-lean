module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount035Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount035Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount035

theorem checked : Mount035Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount035Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount035
