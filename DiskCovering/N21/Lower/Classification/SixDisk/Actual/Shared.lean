module

public import DiskCovering.N21.Lower.Classification.SixDisk.Data
meta import DiskCovering.N21.Lower.Classification.SixDisk.Data
public import DiskCovering.N21.Lower.Classification.SixDisk.CompactChecks
meta import DiskCovering.N21.Lower.Classification.SixDisk.CompactChecks

@[expose] public section

namespace DiskCovering.N21.Lower.Classification.SixDisk.Actual

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table_check : Energy.Analytic.Exact.CosineBoxCertificate.tableCheck DiskCovering.N21.Lower.Classification.SixDisk.Data.lookup.rows.toList = true := by
  native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lookup_check : DiskCovering.N21.Lower.Classification.SixDisk.Data.lookup.check = true := by
  native_decide

end DiskCovering.N21.Lower.Classification.SixDisk.Actual
