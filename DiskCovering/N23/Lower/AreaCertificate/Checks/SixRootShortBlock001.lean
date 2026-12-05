module

public import DiskCovering.N23.Lower.AreaCertificate.Data.SixRootShortBlock001
public import DiskCovering.N23.Lower.AreaCertificate.Check
meta import DiskCovering.N23.Lower.AreaCertificate.Data.SixRootShortBlock001
meta import DiskCovering.N23.Lower.AreaCertificate.Check

@[expose] public section

namespace DiskCovering.N23.AreaCertificate.SixRootShortBlock001

theorem checked : entries.all AreaCertificate.check = true := by
  native_decide

end DiskCovering.N23.AreaCertificate.SixRootShortBlock001
