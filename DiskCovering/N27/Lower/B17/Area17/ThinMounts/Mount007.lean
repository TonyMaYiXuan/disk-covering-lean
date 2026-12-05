module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount007Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount007Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount007

theorem checked : Mount007Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount007Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount007
