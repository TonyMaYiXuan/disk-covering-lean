module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount003Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount003Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount003

theorem checked : Mount003Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount003Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount003
