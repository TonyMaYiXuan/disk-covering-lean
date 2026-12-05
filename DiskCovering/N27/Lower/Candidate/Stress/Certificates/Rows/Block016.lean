module

public import DiskCovering.Exact.Interval.IntervalCheckRow
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block000
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block007
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block009
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block010

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

namespace SC016

def rows : Array IntervalCheckRow.Row := #[
  .add sb227 sb230 sb231,
  .add sb231 sb117 sb231,
  .add sb226 sb169 sb232,
  .add sb228 sb171 sb233,
  .mul sb117 sb232 sb117,
  .mul sb117 sb233 sb117,
  .mul sb161 sb232 sb234,
  .add sb234 sb117 sb234,
  .mul sb163 sb233 sb235,
  .add sb117 sb235 sb235,
  .add sb235 sb117 sb235,
  .mul sb10 sb232 sb232,
  .mul sb207 sb233 sb236,
  .add sb232 sb236 sb237,
  .add sb237 sb117 sb237,
  .add sb10 sb157 sb238,
  .add sb117 sb159 sb159,
  .mul sb161 sb238 sb239,
  .mul sb117 sb159 sb117,
  .add sb239 sb117 sb239,
  .mul sb117 sb238 sb117,
  .mul sb163 sb159 sb240,
  .add sb117 sb240 sb240]

end SC016

end DiskCovering.N27.Upper.StressChart.Circuit
