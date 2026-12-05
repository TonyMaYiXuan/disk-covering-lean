module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount026Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount026Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount026

theorem checked : Mount026Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount026Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount026
