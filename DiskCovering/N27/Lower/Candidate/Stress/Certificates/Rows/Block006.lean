module

public import DiskCovering.Exact.Interval.IntervalCheckRow
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block000
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block001
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block002
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block006

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

namespace SC006

def rows : Array IntervalCheckRow.Row := #[
  .add sb122 sb123 sb124,
  .mul sb4 sb124 sb125,
  .add sb117 sb125 sb125,
  .mul sb10 sb49 sb49,
  .add sb49 sb117 sb49,
  .mul sb10 sb17 sb17,
  .add sb10 sb117 sb10,
  .mul sb0 sb10 sb126,
  .add sb17 sb126 sb127,
  .mul sb127 sb19 sb128,
  .mul sb10 sb0 sb126,
  .add sb126 sb126 sb129,
  .add sb129 sb10 sb130,
  .add sb130 sb117 sb130,
  .mul sb130 sb19 sb131,
  .mul sb131 sb19 sb132,
  .neg sb132 sb133,
  .mul sb18 sb133 sb134,
  .add sb128 sb134 sb135,
  .neg sb135 sb136,
  .add sb117 sb136 sb136,
  .mul sb136 sb24 sb137,
  .mul sb117 sb24 sb117]

end SC006

end DiskCovering.N27.Upper.StressChart.Circuit
