module

public import DiskCovering.N13.Lower.Metric.Exclusion
meta import DiskCovering.N13.Lower.Metric.Exclusion
meta import DiskCovering.N13.Lower.Metric.Partition
meta import DiskCovering.N13.Lower.Metric.Catalog
meta import DiskCovering.N13.Lower.Metric.Payload
meta import DiskCovering.N13.Lower.Metric.Checker
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Basic

@[expose] public section

namespace DiskCovering.N13.Metric

theorem mask_rules_checked : checkCoverBits = true := by native_decide

end DiskCovering.N13.Metric
