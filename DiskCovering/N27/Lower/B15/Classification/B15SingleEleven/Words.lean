module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Words.Group000
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Words.Group001
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Words.Group002
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Words.Group003
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Words.Group004
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Words.Group005
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Words.Group006
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Words.Group007
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Words.Group008
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Words.Group009
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Words.Group010
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Words.Group011
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Words.Group012
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Words.Group013
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Words.Group014
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Words.Group015
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Words.Group016
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Words.Group017
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Words.Group018
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Words.Group019
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Words.Group020

@[expose] public section

open DiskCovering.N27.Posterior.Product

namespace DiskCovering.N27.Classification.B15SingleEleven.Words

theorem valid : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atWord 0 12088 :=
  (Ranges.append (Ranges.append (Ranges.append (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Words.Group000.valid DiskCovering.N27.Classification.B15SingleEleven.Words.Group001.valid) (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Words.Group002.valid (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Words.Group003.valid DiskCovering.N27.Classification.B15SingleEleven.Words.Group004.valid))) (Ranges.append (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Words.Group005.valid DiskCovering.N27.Classification.B15SingleEleven.Words.Group006.valid) (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Words.Group007.valid (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Words.Group008.valid DiskCovering.N27.Classification.B15SingleEleven.Words.Group009.valid)))) (Ranges.append (Ranges.append (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Words.Group010.valid DiskCovering.N27.Classification.B15SingleEleven.Words.Group011.valid) (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Words.Group012.valid (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Words.Group013.valid DiskCovering.N27.Classification.B15SingleEleven.Words.Group014.valid))) (Ranges.append (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Words.Group015.valid (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Words.Group016.valid DiskCovering.N27.Classification.B15SingleEleven.Words.Group017.valid)) (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Words.Group018.valid (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Words.Group019.valid DiskCovering.N27.Classification.B15SingleEleven.Words.Group020.valid)))))

theorem each (i : Fin 12088) : DiskCovering.N27.Classification.B15SingleEleven.atWord i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Classification.B15SingleEleven.Words
