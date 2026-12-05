module

public import DiskCovering.Exact.Interval.IntervalCheckRow
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block000
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block003
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block004
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block007
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block009
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block011

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

namespace SC019

def rows : Array IntervalCheckRow.Row := #[
  .add sb117 sb258 sb258,
  .add sb258 sb117 sb258,
  .add sb100 sb202 sb259,
  .add sb102 sb202 sb260,
  .mul sb117 sb259 sb117,
  .mul sb117 sb260 sb117,
  .mul sb10 sb259 sb259,
  .mul sb12 sb260 sb261,
  .add sb259 sb261 sb262,
  .add sb262 sb117 sb262,
  .mul sb16 sb259 sb263,
  .add sb263 sb117 sb263,
  .mul sb117 sb71 sb117,
  .mul sb117 sb73 sb117,
  .mul sb16 sb71 sb264,
  .add sb264 sb117 sb264,
  .mul sb166 sb73 sb265,
  .add sb117 sb265 sb265,
  .add sb265 sb117 sb265,
  .mul sb117 sb100 sb117,
  .mul sb117 sb102 sb117,
  .mul sb16 sb100 sb266,
  .add sb266 sb117 sb266,
  .mul sb166 sb102 sb267]

end SC019

end DiskCovering.N27.Upper.StressChart.Circuit
