module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount051Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount051Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount051

theorem checked : Mount051Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount051Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount051
