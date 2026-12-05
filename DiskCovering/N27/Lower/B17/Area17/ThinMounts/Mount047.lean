module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount047Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount047Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount047

theorem checked : Mount047Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount047Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount047
