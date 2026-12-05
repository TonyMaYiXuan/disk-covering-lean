module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount055Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount055Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount055

theorem checked : Mount055Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount055Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount055
