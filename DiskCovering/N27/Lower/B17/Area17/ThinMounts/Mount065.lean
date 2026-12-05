module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount065Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount065Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount065

theorem checked : Mount065Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount065Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount065
