module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount060Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount060Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount060

theorem checked : Mount060Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount060Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount060
