module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Words.Group000
public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Words.Group001
public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Words.Group002
public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Words.Group003
public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Words.Group004
public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Words.Group005

@[expose] public section

open DiskCovering.N27.Posterior.Product

namespace DiskCovering.N27.Classification.B15SingleTen.Words

theorem valid : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atWord 0 2967 :=
  (Ranges.append (Ranges.append DiskCovering.N27.Classification.B15SingleTen.Words.Group000.valid (Ranges.append DiskCovering.N27.Classification.B15SingleTen.Words.Group001.valid DiskCovering.N27.Classification.B15SingleTen.Words.Group002.valid)) (Ranges.append DiskCovering.N27.Classification.B15SingleTen.Words.Group003.valid (Ranges.append DiskCovering.N27.Classification.B15SingleTen.Words.Group004.valid DiskCovering.N27.Classification.B15SingleTen.Words.Group005.valid)))

theorem each (i : Fin 2967) : DiskCovering.N27.Classification.B15SingleTen.atWord i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Classification.B15SingleTen.Words
