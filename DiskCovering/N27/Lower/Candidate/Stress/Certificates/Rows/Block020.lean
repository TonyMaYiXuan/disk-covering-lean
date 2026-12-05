module

public import DiskCovering.Exact.Interval.IntervalCheckRow
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block000
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block008
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block009
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block010
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block011

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

namespace SC020

def rows : Array IntervalCheckRow.Row := #[
  .add sb117 sb267 sb267,
  .add sb267 sb117 sb267,
  .mul sb10 sb117 sb117,
  .mul sb10 sb180 sb180,
  .add sb117 sb180 sb180,
  .mul sb10 sb181 sb181,
  .mul sb10 sb182 sb182,
  .add sb117 sb182 sb182,
  .mul sb10 sb197 sb197,
  .add sb117 sb197 sb197,
  .mul sb10 sb198 sb198,
  .add sb117 sb198 sb198,
  .mul sb10 sb205 sb205,
  .add sb117 sb205 sb205,
  .mul sb10 sb209 sb209,
  .add sb117 sb209 sb209,
  .mul sb10 sb213 sb213,
  .mul sb10 sb216 sb216,
  .add sb117 sb216 sb216,
  .mul sb10 sb222 sb222,
  .add sb117 sb222 sb222,
  .mul sb10 sb224 sb224,
  .add sb117 sb224 sb224]

end SC020

end DiskCovering.N27.Upper.StressChart.Circuit
