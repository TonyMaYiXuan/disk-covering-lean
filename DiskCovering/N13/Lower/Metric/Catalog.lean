module

public import DiskCovering.N13.Lower.Metric.Payload
meta import DiskCovering.N13.Lower.Metric.Payload
meta import DiskCovering.N13.Lower.Metric.Checker
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.Basic

@[expose] public section

namespace DiskCovering.N13.Metric

theorem catalog_accepted : checkCatalog catalogPayload = true := by native_decide

end DiskCovering.N13.Metric
