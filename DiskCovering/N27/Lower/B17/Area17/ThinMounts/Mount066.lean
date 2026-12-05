module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount066Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount066Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount066

theorem checked : Mount066Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount066Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount066
