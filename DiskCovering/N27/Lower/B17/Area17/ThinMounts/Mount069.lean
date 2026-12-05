module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount069Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount069Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount069

theorem checked : Mount069Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount069Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount069
