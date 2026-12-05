module

public import DiskCovering.N27.Lower.B14.Area14.Prefix12.Block0
public import DiskCovering.N27.Lower.B14.Area14.Prefix12.Block1
public import DiskCovering.N27.Lower.B14.Area14.Prefix12.Block2

@[expose] public section

namespace DiskCovering.N27.Classification.Area14

set_option maxRecDepth 100000

theorem prefixes_12 (a b c : Fin 3) : prefixCheck 12 a b c = true := by
  fin_cases a
  · exact Prefix12.Block0.checked b c
  · exact Prefix12.Block1.checked b c
  · exact Prefix12.Block2.checked b c

end DiskCovering.N27.Classification.Area14
