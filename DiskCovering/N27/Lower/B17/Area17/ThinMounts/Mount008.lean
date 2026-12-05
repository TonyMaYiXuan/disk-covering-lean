module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount008Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount008Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount008

theorem checked : Mount008Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount008Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount008
