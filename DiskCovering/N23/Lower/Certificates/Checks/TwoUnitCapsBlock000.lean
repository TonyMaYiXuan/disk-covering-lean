module

public import DiskCovering.N23.Lower.Certificates.Data.TwoUnitCapsBlock000
public import DiskCovering.N23.Lower.Certificates.Check
meta import DiskCovering.N23.Lower.Certificates.Data.TwoUnitCapsBlock000
meta import DiskCovering.N23.Lower.Certificates.Check

@[expose] public section

namespace DiskCovering.N23.Lower.Certificates.Checks.AreaCertificate.TwoUnitCapsBlock000
open Data.AreaCertificate.TwoUnitCapsBlock000 (entries)
open DiskCovering.N23.Lower.Certificates.AreaCertificate (check)

theorem checked : entries.all DiskCovering.N23.Lower.Certificates.AreaCertificate.check = true := by
  native_decide

end DiskCovering.N23.Lower.Certificates.Checks.AreaCertificate.TwoUnitCapsBlock000
