module

public import DiskCovering.N23.Lower.Residual.Certificate

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.Directory

def CertifiedSource (s : Source) : Prop :=
  ∃ r : Record, DiskCovering.N23.Lower.Residual.check r = true ∧ r.source = s

end DiskCovering.N23.Lower.Residual.Directory
