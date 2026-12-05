module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount068Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount068Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount068

theorem checked : Mount068Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount068Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount068
