module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount064Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount064Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount064

theorem checked : Mount064Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount064Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount064
