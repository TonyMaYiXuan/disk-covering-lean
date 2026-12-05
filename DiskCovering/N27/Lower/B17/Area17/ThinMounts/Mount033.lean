module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount033Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount033Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount033

theorem checked : Mount033Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount033Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount033
