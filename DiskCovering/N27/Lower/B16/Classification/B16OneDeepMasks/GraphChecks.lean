module

public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.GraphChecks.Group000
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.GraphChecks.Group001
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.GraphChecks.Group002
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.GraphChecks.Group003

@[expose] public section

open DiskCovering.N27.Posterior.Product

namespace DiskCovering.N27.Classification.B16OneDeepMasks.GraphChecks

theorem valid : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.check 0 2002 :=
  (Ranges.append (Ranges.append DiskCovering.N27.Classification.B16OneDeepMasks.GraphChecks.Group000.valid DiskCovering.N27.Classification.B16OneDeepMasks.GraphChecks.Group001.valid) (Ranges.append DiskCovering.N27.Classification.B16OneDeepMasks.GraphChecks.Group002.valid DiskCovering.N27.Classification.B16OneDeepMasks.GraphChecks.Group003.valid))

theorem each (i : Fin 2002) : DiskCovering.N27.Classification.B16OneDeepMasks.actual.check i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Classification.B16OneDeepMasks.GraphChecks
