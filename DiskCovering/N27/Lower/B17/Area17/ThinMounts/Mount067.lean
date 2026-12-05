module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount067Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount067Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount067

theorem checked : Mount067Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount067Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount067
