module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount030Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount030Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount030

theorem checked : Mount030Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount030Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount030
