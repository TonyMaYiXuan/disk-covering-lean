module

public import DiskCovering.N13.Lower.Energy.Exclusion
meta import DiskCovering.N13.Lower.Energy.Exclusion
meta import DiskCovering.N13.Lower.Energy.Partition
meta import DiskCovering.N13.Lower.Energy.Catalog
meta import DiskCovering.N13.Lower.Energy.Payload
meta import DiskCovering.N13.Lower.Energy.Checker
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Basic

@[expose] public section

namespace DiskCovering.N13.Lower.Energy.Metric

theorem mask_rules_checked : checkCoverBits = true := by native_decide

end DiskCovering.N13.Lower.Energy.Metric
