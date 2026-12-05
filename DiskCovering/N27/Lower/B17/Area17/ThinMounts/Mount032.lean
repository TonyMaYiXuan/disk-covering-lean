module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount032Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount032Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount032

theorem checked : Mount032Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount032Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount032
