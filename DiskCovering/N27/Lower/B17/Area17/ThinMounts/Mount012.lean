module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount012Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount012Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount012

theorem checked : Mount012Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount012Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount012
