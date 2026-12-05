module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount053Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount053Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount053

theorem checked : Mount053Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount053Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount053
