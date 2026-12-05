module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Maps.Group000
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Maps.Group001
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Maps.Group002
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Maps.Group003
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Maps.Group004
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Maps.Group005
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Maps.Group006
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Maps.Group007
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Maps.Group008
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Maps.Group009
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Maps.Group010
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Maps.Group011
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Maps.Group012
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Maps.Group013
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Maps.Group014

@[expose] public section

open DiskCovering.N27.Posterior.Product

namespace DiskCovering.N27.Classification.B15SingleEleven.Maps

theorem valid : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atMap 0 8400 :=
  (Ranges.append (Ranges.append (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Maps.Group000.valid (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Maps.Group001.valid DiskCovering.N27.Classification.B15SingleEleven.Maps.Group002.valid)) (Ranges.append (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Maps.Group003.valid DiskCovering.N27.Classification.B15SingleEleven.Maps.Group004.valid) (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Maps.Group005.valid DiskCovering.N27.Classification.B15SingleEleven.Maps.Group006.valid))) (Ranges.append (Ranges.append (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Maps.Group007.valid DiskCovering.N27.Classification.B15SingleEleven.Maps.Group008.valid) (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Maps.Group009.valid DiskCovering.N27.Classification.B15SingleEleven.Maps.Group010.valid)) (Ranges.append (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Maps.Group011.valid DiskCovering.N27.Classification.B15SingleEleven.Maps.Group012.valid) (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Maps.Group013.valid DiskCovering.N27.Classification.B15SingleEleven.Maps.Group014.valid))))

theorem each (i : Fin 8400) : DiskCovering.N27.Classification.B15SingleEleven.atMap i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Classification.B15SingleEleven.Maps
