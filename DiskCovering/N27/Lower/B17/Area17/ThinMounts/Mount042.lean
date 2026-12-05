module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount042Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount042Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount042

theorem checked : Mount042Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount042Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount042
