module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount063Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount063Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount063

theorem checked : Mount063Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount063Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount063
