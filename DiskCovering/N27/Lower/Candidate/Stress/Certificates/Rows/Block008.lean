module

public import DiskCovering.Exact.Interval.IntervalCheckRow
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block000
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block002
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block006
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block007

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

namespace SC008

def rows : Array IntervalCheckRow.Row := #[
  .add sb140 sb144 sb145,
  .add sb117 sb145 sb145,
  .mul sb4 sb145 sb146,
  .add sb117 sb146 sb146,
  .mul sb50 sb10 sb50,
  .add sb50 sb50 sb147,
  .add sb117 sb147 sb147,
  .mul sb147 sb55 sb148,
  .mul sb148 sb55 sb149,
  .neg sb149 sb150,
  .mul sb57 sb117 sb117,
  .mul sb4 sb137 sb151,
  .add sb117 sb151 sb151,
  .mul sb16 sb55 sb152,
  .mul sb57 sb150 sb153,
  .add sb152 sb153 sb154,
  .mul sb4 sb154 sb155,
  .add sb117 sb155 sb155,
  .mul sb117 sb20 sb117,
  .mul sb4 sb135 sb156,
  .add sb117 sb156 sb156,
  .mul sb10 sb20 sb20,
  .add sb20 sb117 sb20]

end SC008

end DiskCovering.N27.Upper.StressChart.Circuit
