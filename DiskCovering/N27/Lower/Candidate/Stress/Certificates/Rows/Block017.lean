module

public import DiskCovering.Exact.Interval.IntervalCheckRow
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block000
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block003
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block007
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block010
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block011

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

namespace SC017

def rows : Array IntervalCheckRow.Row := #[
  .add sb240 sb117 sb240,
  .mul sb10 sb71 sb71,
  .add sb117 sb71 sb71,
  .add sb71 sb157 sb241,
  .mul sb10 sb73 sb73,
  .add sb117 sb73 sb73,
  .add sb73 sb159 sb242,
  .mul sb161 sb241 sb243,
  .mul sb117 sb242 sb117,
  .add sb243 sb117 sb243,
  .mul sb117 sb241 sb117,
  .mul sb163 sb242 sb244,
  .add sb117 sb244 sb244,
  .add sb244 sb117 sb244,
  .mul sb16 sb241 sb245,
  .add sb245 sb117 sb245,
  .mul sb166 sb242 sb246,
  .add sb117 sb246 sb246,
  .add sb246 sb117 sb246,
  .add sb71 sb177 sb247,
  .add sb73 sb82 sb248,
  .mul sb117 sb247 sb117,
  .mul sb117 sb248 sb117,
  .mul sb161 sb247 sb249]

end SC017

end DiskCovering.N27.Upper.StressChart.Circuit
