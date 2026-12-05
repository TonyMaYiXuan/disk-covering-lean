module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount022Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount022Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount022

theorem checked : Mount022Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount022Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount022
