module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount009Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount009Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount009

theorem checked : Mount009Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount009Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount009
