module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount005Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount005Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount005

theorem checked : Mount005Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount005Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount005
