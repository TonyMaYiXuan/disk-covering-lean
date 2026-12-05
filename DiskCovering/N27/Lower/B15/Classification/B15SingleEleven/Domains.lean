module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Domains.Group000
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Domains.Group001
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Domains.Group002
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Domains.Group003

@[expose] public section

open DiskCovering.N27.Posterior.Product

namespace DiskCovering.N27.Classification.B15SingleEleven.Domains

theorem valid : Ranges.Valid DiskCovering.N27.Classification.B15SingleEleven.atDomain 0 2048 :=
  (Ranges.append (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Domains.Group000.valid DiskCovering.N27.Classification.B15SingleEleven.Domains.Group001.valid) (Ranges.append DiskCovering.N27.Classification.B15SingleEleven.Domains.Group002.valid DiskCovering.N27.Classification.B15SingleEleven.Domains.Group003.valid))

theorem each (i : Fin 2048) : DiskCovering.N27.Classification.B15SingleEleven.atDomain i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Classification.B15SingleEleven.Domains
