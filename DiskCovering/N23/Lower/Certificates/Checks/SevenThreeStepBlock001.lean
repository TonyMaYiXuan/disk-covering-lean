module

public import DiskCovering.N23.Lower.Certificates.Data.SevenThreeStepBlock001
public import DiskCovering.N23.Lower.Certificates.Check
meta import DiskCovering.N23.Lower.Certificates.Data.SevenThreeStepBlock001
meta import DiskCovering.N23.Lower.Certificates.Check

@[expose] public section

namespace DiskCovering.N23.Lower.Certificates.Checks.AreaCertificate.SevenThreeStepBlock001
open Data.AreaCertificate.SevenThreeStepBlock001 (entries)
open DiskCovering.N23.Lower.Certificates.AreaCertificate (check)

theorem checked : entries.all DiskCovering.N23.Lower.Certificates.AreaCertificate.check = true := by
  native_decide

end DiskCovering.N23.Lower.Certificates.Checks.AreaCertificate.SevenThreeStepBlock001
