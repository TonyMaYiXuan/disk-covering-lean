module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount029Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount029Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount029

theorem checked : Mount029Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount029Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount029
