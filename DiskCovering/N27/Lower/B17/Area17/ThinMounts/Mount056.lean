module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount056Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount056Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount056

theorem checked : Mount056Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount056Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount056
