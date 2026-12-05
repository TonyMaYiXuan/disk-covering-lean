module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount074Data
meta import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Mount074Data

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounts.Mount074

theorem checked : Mount074Data.rows.all validates = true := by native_decide

def block : WordBlock := collect Mount074Data.rows checked

end DiskCovering.N27.Classification.Area17.ThinMounts.Mount074
