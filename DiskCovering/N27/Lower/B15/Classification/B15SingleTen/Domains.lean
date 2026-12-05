module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Domains.Group000
public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Domains.Group001

@[expose] public section

open DiskCovering.N27.Posterior.Product

namespace DiskCovering.N27.Classification.B15SingleTen.Domains

theorem valid : Ranges.Valid DiskCovering.N27.Classification.B15SingleTen.atDomain 0 1024 :=
  (Ranges.append DiskCovering.N27.Classification.B15SingleTen.Domains.Group000.valid DiskCovering.N27.Classification.B15SingleTen.Domains.Group001.valid)

theorem each (i : Fin 1024) : DiskCovering.N27.Classification.B15SingleTen.atDomain i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Classification.B15SingleTen.Domains
