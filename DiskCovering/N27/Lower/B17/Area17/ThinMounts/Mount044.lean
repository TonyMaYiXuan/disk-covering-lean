module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount044Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount044Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount044

theorem checked : Mount044Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount044Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount044
