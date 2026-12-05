module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount018Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount018Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount018

theorem checked : Mount018Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount018Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount018
