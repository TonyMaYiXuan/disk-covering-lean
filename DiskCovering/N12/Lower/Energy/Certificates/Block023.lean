module

public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N12.Lower.Energy.Certificates.Inputs
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.N12.Lower.Energy.Certificates.Inputs

@[expose] public section
namespace DiskCovering.N12.Lower.Energy.Certificates.Metric
open DiskCovering.N12.Lower.Energy.Metric (FarkasInput)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem metricCertificates23_checked :
    metricCertificates23.all DiskCovering.N12.Lower.Energy.Metric.FarkasInput.check = true := by native_decide

end DiskCovering.N12.Lower.Energy.Certificates.Metric
