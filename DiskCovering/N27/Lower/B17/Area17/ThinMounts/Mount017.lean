module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount017Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount017Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount017

theorem checked : Mount017Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount017Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount017
