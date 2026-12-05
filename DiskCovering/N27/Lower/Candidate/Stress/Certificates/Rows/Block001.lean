module

public import DiskCovering.Exact.Interval.IntervalCheckRow
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block000
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block001
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block002

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

namespace SC001

def rows : Array IntervalCheckRow.Row := #[
  .add sb10 sb22 sb23,
  .inv sb16 sb24,
  .mul sb23 sb24 sb25,
  .neg sb14 sb26,
  .add sb10 sb26 sb27,
  .inv sb15 sb28,
  .mul sb27 sb28 sb29,
  .add sb25 sb29 sb30,
  .neg sb10 sb31,
  .add sb20 sb31 sb32,
  .mul sb32 sb24 sb33,
  .mul sb16 sb1 sb34,
  .mul sb34 sb28 sb35,
  .add sb33 sb35 sb36,
  .neg sb30 sb37,
  .add sb22 sb37 sb38,
  .mul sb12 sb36 sb39,
  .add sb38 sb39 sb40,
  .mul sb12 sb3 sb41,
  .mul sb41 sb3 sb42,
  .neg sb42 sb43,
  .add sb10 sb43 sb44,
  .add sb10 sb42 sb45,
  .inv sb45 sb46]

end SC001

end DiskCovering.N27.Upper.StressChart.Circuit
