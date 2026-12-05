module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Maps.Group000
public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Maps.Group001
public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Maps.Group002
public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Maps.Group003
public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Maps.Group004
public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Maps.Group005
public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Maps.Group006

@[expose] public section

open DiskCovering.N27.Posterior.Product

namespace DiskCovering.N27.Classification.B15SingleTen.Maps

theorem valid : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atMap 0 3709 :=
  (Ranges.append (Ranges.append DiskCovering.N27.Classification.B15SingleTen.Maps.Group000.valid (Ranges.append DiskCovering.N27.Classification.B15SingleTen.Maps.Group001.valid DiskCovering.N27.Classification.B15SingleTen.Maps.Group002.valid)) (Ranges.append (Ranges.append DiskCovering.N27.Classification.B15SingleTen.Maps.Group003.valid DiskCovering.N27.Classification.B15SingleTen.Maps.Group004.valid) (Ranges.append DiskCovering.N27.Classification.B15SingleTen.Maps.Group005.valid DiskCovering.N27.Classification.B15SingleTen.Maps.Group006.valid)))

theorem each (i : Fin 3709) : DiskCovering.N27.Classification.B15SingleTen.atMap i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Classification.B15SingleTen.Maps
