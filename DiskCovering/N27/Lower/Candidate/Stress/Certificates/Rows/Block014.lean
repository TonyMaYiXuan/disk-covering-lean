module

public import DiskCovering.Exact.Interval.IntervalCheckRow
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block000
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block001
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block003
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block007
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block008
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block009

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

namespace SC014

def rows : Array IntervalCheckRow.Row := #[
  .add sb206 sb208 sb209,
  .add sb209 sb117 sb209,
  .add sb201 sb169 sb210,
  .mul sb10 sb86 sb86,
  .add sb201 sb86 sb211,
  .mul sb117 sb210 sb117,
  .mul sb117 sb211 sb117,
  .mul sb161 sb210 sb212,
  .add sb212 sb117 sb212,
  .mul sb166 sb211 sb213,
  .add sb117 sb213 sb213,
  .add sb213 sb117 sb213,
  .mul sb31 sb210 sb214,
  .mul sb207 sb211 sb215,
  .add sb214 sb215 sb216,
  .add sb216 sb117 sb216,
  .mul sb10 sb114 sb114,
  .add sb117 sb114 sb114,
  .mul sb24 sb84 sb217,
  .add sb114 sb217 sb218,
  .mul sb200 sb84 sb219,
  .add sb117 sb219 sb219,
  .mul sb117 sb218 sb117]

end SC014

end DiskCovering.N27.Upper.StressChart.Circuit
