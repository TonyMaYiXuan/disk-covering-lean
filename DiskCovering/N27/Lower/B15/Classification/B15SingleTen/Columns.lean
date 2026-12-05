module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Columns.Group000
public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Columns.Group001
public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Columns.Group002
public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Columns.Group003
public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Columns.Group004
public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Columns.Group005
public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Columns.Group006
public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Columns.Group007
public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Columns.Group008
public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Columns.Group009
public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Columns.Group010
public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Columns.Group011
public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Columns.Group012
public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Columns.Group013

@[expose] public section

open DiskCovering.N27.Posterior.Product

namespace DiskCovering.N27.Classification.B15SingleTen.Columns

theorem valid : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atColumn 0 8008 :=
  (Ranges.append (Ranges.append (Ranges.append DiskCovering.N27.Classification.B15SingleTen.Columns.Group000.valid (Ranges.append DiskCovering.N27.Classification.B15SingleTen.Columns.Group001.valid DiskCovering.N27.Classification.B15SingleTen.Columns.Group002.valid)) (Ranges.append (Ranges.append DiskCovering.N27.Classification.B15SingleTen.Columns.Group003.valid DiskCovering.N27.Classification.B15SingleTen.Columns.Group004.valid) (Ranges.append DiskCovering.N27.Classification.B15SingleTen.Columns.Group005.valid DiskCovering.N27.Classification.B15SingleTen.Columns.Group006.valid))) (Ranges.append (Ranges.append DiskCovering.N27.Classification.B15SingleTen.Columns.Group007.valid (Ranges.append DiskCovering.N27.Classification.B15SingleTen.Columns.Group008.valid DiskCovering.N27.Classification.B15SingleTen.Columns.Group009.valid)) (Ranges.append (Ranges.append DiskCovering.N27.Classification.B15SingleTen.Columns.Group010.valid DiskCovering.N27.Classification.B15SingleTen.Columns.Group011.valid) (Ranges.append DiskCovering.N27.Classification.B15SingleTen.Columns.Group012.valid DiskCovering.N27.Classification.B15SingleTen.Columns.Group013.valid))))

theorem each (i : Fin 8008) : DiskCovering.N27.Classification.B15SingleTen.atColumn i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Classification.B15SingleTen.Columns
