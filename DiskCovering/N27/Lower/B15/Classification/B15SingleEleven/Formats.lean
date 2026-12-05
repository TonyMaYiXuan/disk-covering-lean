module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Formats.Group000
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Formats.Group001
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Formats.Group002
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Formats.Group003
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Formats.Group004
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Formats.Group005
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Formats.Group006
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Formats.Group007
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Formats.Group008
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Formats.Group009
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Formats.Group010
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Formats.Group011
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Formats.Group012
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Formats.Group013
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Formats.Group014
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Formats.Group015
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Formats.Group016
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Formats.Group017
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Formats.Group018
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Formats.Group019
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Formats.Group020

@[expose] public section

open DiskCovering.N27.Posterior.Product

namespace DiskCovering.N27.Classification.B15SingleEleven.Formats

theorem valid : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atFormat 0 12088 :=
  (Ranges.append (Ranges.append (Ranges.append (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Formats.Group000.valid DiskCovering.N27.Classification.B15SingleEleven.Formats.Group001.valid) (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Formats.Group002.valid (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Formats.Group003.valid DiskCovering.N27.Classification.B15SingleEleven.Formats.Group004.valid))) (Ranges.append (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Formats.Group005.valid DiskCovering.N27.Classification.B15SingleEleven.Formats.Group006.valid) (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Formats.Group007.valid (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Formats.Group008.valid DiskCovering.N27.Classification.B15SingleEleven.Formats.Group009.valid)))) (Ranges.append (Ranges.append (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Formats.Group010.valid DiskCovering.N27.Classification.B15SingleEleven.Formats.Group011.valid) (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Formats.Group012.valid (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Formats.Group013.valid DiskCovering.N27.Classification.B15SingleEleven.Formats.Group014.valid))) (Ranges.append (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Formats.Group015.valid (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Formats.Group016.valid DiskCovering.N27.Classification.B15SingleEleven.Formats.Group017.valid)) (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Formats.Group018.valid (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Formats.Group019.valid DiskCovering.N27.Classification.B15SingleEleven.Formats.Group020.valid)))))

theorem each (i : Fin 12088) : DiskCovering.N27.Classification.B15SingleEleven.atFormat i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Classification.B15SingleEleven.Formats
