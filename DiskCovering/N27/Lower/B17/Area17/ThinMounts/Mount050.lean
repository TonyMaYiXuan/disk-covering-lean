module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount050Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount050Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount050

theorem checked : Mount050Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount050Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount050
