module

public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.WordChecks.Group000
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.WordChecks.Group001
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.WordChecks.Group002
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.WordChecks.Group003
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.WordChecks.Group004
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.WordChecks.Group005
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.WordChecks.Group006

@[expose] public section

open DiskCovering.N27.Posterior.Product

namespace DiskCovering.N27.Classification.B16OneDeepMasks.WordChecks

theorem valid : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.gate 0 3522 :=
  (Ranges.append (Ranges.append DiskCovering.N27.Classification.B16OneDeepMasks.WordChecks.Group000.valid (Ranges.append DiskCovering.N27.Classification.B16OneDeepMasks.WordChecks.Group001.valid DiskCovering.N27.Classification.B16OneDeepMasks.WordChecks.Group002.valid)) (Ranges.append (Ranges.append DiskCovering.N27.Classification.B16OneDeepMasks.WordChecks.Group003.valid DiskCovering.N27.Classification.B16OneDeepMasks.WordChecks.Group004.valid) (Ranges.append DiskCovering.N27.Classification.B16OneDeepMasks.WordChecks.Group005.valid DiskCovering.N27.Classification.B16OneDeepMasks.WordChecks.Group006.valid)))

theorem each (i : Fin 3522) : DiskCovering.N27.Classification.B16OneDeepMasks.actual.gate i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Classification.B16OneDeepMasks.WordChecks
