module

public import DiskCovering.Exact.Interval.IntervalCheckRow
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block000
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block001
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block002
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block006

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

namespace SC007

def rows : Array IntervalCheckRow.Row := #[
  .mul sb23 sb117 sb117,
  .add sb137 sb117 sb137,
  .mul sb117 sb1 sb117,
  .mul sb13 sb117 sb117,
  .mul sb117 sb28 sb117,
  .mul sb27 sb117 sb117,
  .mul sb117 sb2 sb117,
  .mul sb50 sb117 sb117,
  .mul sb117 sb55 sb117,
  .mul sb117 sb17 sb117,
  .mul sb0 sb117 sb117,
  .mul sb117 sb19 sb117,
  .mul sb117 sb0 sb117,
  .mul sb18 sb117 sb117,
  .mul sb13 sb10 sb13,
  .add sb13 sb13 sb138,
  .neg sb138 sb139,
  .add sb117 sb139 sb139,
  .mul sb139 sb28 sb140,
  .add sb117 sb138 sb138,
  .mul sb138 sb28 sb141,
  .mul sb141 sb28 sb142,
  .neg sb142 sb143,
  .mul sb27 sb143 sb144]

end SC007

end DiskCovering.N27.Upper.StressChart.Circuit
