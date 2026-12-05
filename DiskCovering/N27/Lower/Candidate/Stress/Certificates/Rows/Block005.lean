module

public import DiskCovering.Exact.Interval.IntervalCheckRow
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block000
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block001
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block002
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

namespace SC005

def rows : Array IntervalCheckRow.Row := #[
  .add sb4 sb115 sb116,
  .subset sb117 sb117,
  .mul sb117 sb3 sb117,
  .mul sb12 sb117 sb117,
  .add sb117 sb117 sb117,
  .mul sb41 sb117 sb117,
  .neg sb117 sb117,
  .mul sb117 sb46 sb117,
  .mul sb4 sb117 sb117,
  .mul sb12 sb10 sb12,
  .add sb117 sb12 sb12,
  .mul sb41 sb10 sb41,
  .add sb41 sb41 sb118,
  .add sb117 sb118 sb118,
  .mul sb118 sb46 sb119,
  .mul sb119 sb46 sb120,
  .neg sb120 sb121,
  .mul sb117 sb49 sb117,
  .mul sb16 sb117 sb117,
  .mul sb48 sb117 sb117,
  .mul sb16 sb10 sb16,
  .add sb117 sb16 sb16,
  .mul sb16 sb46 sb122,
  .mul sb48 sb121 sb123]

end SC005

end DiskCovering.N27.Upper.StressChart.Circuit
