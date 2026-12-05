module

public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.KeyChecks.Group000
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.KeyChecks.Group001
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.KeyChecks.Group002
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.KeyChecks.Group003
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.KeyChecks.Group004
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.KeyChecks.Group005
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.KeyChecks.Group006

@[expose] public section

open DiskCovering.N27.Posterior.Product

namespace DiskCovering.N27.Classification.B16OneDeepMasks.KeyChecks

theorem valid : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMaps.atWord 0 3522 :=
  (Ranges.append (Ranges.append DiskCovering.N27.Classification.B16OneDeepMasks.KeyChecks.Group000.valid (Ranges.append DiskCovering.N27.Classification.B16OneDeepMasks.KeyChecks.Group001.valid DiskCovering.N27.Classification.B16OneDeepMasks.KeyChecks.Group002.valid)) (Ranges.append (Ranges.append DiskCovering.N27.Classification.B16OneDeepMasks.KeyChecks.Group003.valid DiskCovering.N27.Classification.B16OneDeepMasks.KeyChecks.Group004.valid) (Ranges.append DiskCovering.N27.Classification.B16OneDeepMasks.KeyChecks.Group005.valid DiskCovering.N27.Classification.B16OneDeepMasks.KeyChecks.Group006.valid)))

theorem each (i : Fin 3522) : DiskCovering.N27.Classification.B16OneDeepMaps.atWord i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Classification.B16OneDeepMasks.KeyChecks
