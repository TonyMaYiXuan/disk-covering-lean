module

public import DiskCovering.Exact.Interval.IntervalCheckRow
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block000
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block001
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block007
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block008
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block010
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block011

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

namespace SC021

def rows : Array IntervalCheckRow.Row := #[
  .mul sb10 sb225 sb225,
  .add sb117 sb225 sb225,
  .mul sb10 sb231 sb231,
  .add sb117 sb231 sb231,
  .mul sb10 sb235 sb235,
  .mul sb10 sb237 sb237,
  .add sb117 sb237 sb237,
  .mul sb10 sb239 sb239,
  .add sb117 sb239 sb239,
  .mul sb10 sb243 sb243,
  .add sb117 sb243 sb243,
  .mul sb10 sb245 sb245,
  .add sb117 sb245 sb245,
  .mul sb10 sb246 sb246,
  .mul sb10 sb264 sb264,
  .add sb117 sb264 sb264,
  .mul sb10 sb265 sb265,
  .mul sb10 sb266 sb266,
  .add sb117 sb266 sb266,
  .mul sb10 sb267 sb267,
  .mul sb10 sb185 sb185,
  .add sb117 sb185 sb185,
  .mul sb31 sb117 sb117,
  .mul sb31 sb174 sb176]

end SC021

end DiskCovering.N27.Upper.StressChart.Circuit
