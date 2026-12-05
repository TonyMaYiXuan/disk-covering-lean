module

public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.MapChecks.Group000
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.MapChecks.Group001
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.MapChecks.Group002
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.MapChecks.Group003
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.MapChecks.Group004
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.MapChecks.Group005
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.MapChecks.Group006
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.MapChecks.Group007
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.MapChecks.Group008
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.MapChecks.Group009
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.MapChecks.Group010
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.MapChecks.Group011
public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.MapChecks.Group012

@[expose] public section

open DiskCovering.N27.Posterior.Product

namespace DiskCovering.N27.Classification.B16OneDeepMasks.MapChecks

theorem valid : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMaps.atMap 0 7417 :=
  (Ranges.append (Ranges.append (Ranges.append DiskCovering.N27.Classification.B16OneDeepMasks.MapChecks.Group000.valid (Ranges.append DiskCovering.N27.Classification.B16OneDeepMasks.MapChecks.Group001.valid DiskCovering.N27.Classification.B16OneDeepMasks.MapChecks.Group002.valid)) (Ranges.append DiskCovering.N27.Classification.B16OneDeepMasks.MapChecks.Group003.valid (Ranges.append DiskCovering.N27.Classification.B16OneDeepMasks.MapChecks.Group004.valid DiskCovering.N27.Classification.B16OneDeepMasks.MapChecks.Group005.valid))) (Ranges.append (Ranges.append DiskCovering.N27.Classification.B16OneDeepMasks.MapChecks.Group006.valid (Ranges.append DiskCovering.N27.Classification.B16OneDeepMasks.MapChecks.Group007.valid DiskCovering.N27.Classification.B16OneDeepMasks.MapChecks.Group008.valid)) (Ranges.append (Ranges.append DiskCovering.N27.Classification.B16OneDeepMasks.MapChecks.Group009.valid DiskCovering.N27.Classification.B16OneDeepMasks.MapChecks.Group010.valid) (Ranges.append DiskCovering.N27.Classification.B16OneDeepMasks.MapChecks.Group011.valid DiskCovering.N27.Classification.B16OneDeepMasks.MapChecks.Group012.valid))))

theorem each (i : Fin 7417) : DiskCovering.N27.Classification.B16OneDeepMaps.atMap i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Classification.B16OneDeepMasks.MapChecks
