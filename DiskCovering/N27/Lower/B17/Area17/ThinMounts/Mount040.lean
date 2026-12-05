module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount040Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount040Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount040

theorem checked : Mount040Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount040Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount040
