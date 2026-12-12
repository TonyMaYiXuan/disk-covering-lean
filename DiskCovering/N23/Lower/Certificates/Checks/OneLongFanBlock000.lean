module

public import DiskCovering.N23.Lower.Certificates.Data.OneLongFanBlock000
public import DiskCovering.N23.Lower.Certificates.Check
meta import DiskCovering.N23.Lower.Certificates.Data.OneLongFanBlock000
meta import DiskCovering.N23.Lower.Certificates.Check

@[expose] public section

namespace DiskCovering.N23.Lower.Certificates.Checks.AreaCertificate.OneLongFanBlock000
open Data.AreaCertificate.OneLongFanBlock000 (entries)
open DiskCovering.N23.Lower.Certificates.AreaCertificate (check)

theorem checked : entries.all DiskCovering.N23.Lower.Certificates.AreaCertificate.check = true := by
  native_decide

end DiskCovering.N23.Lower.Certificates.Checks.AreaCertificate.OneLongFanBlock000
