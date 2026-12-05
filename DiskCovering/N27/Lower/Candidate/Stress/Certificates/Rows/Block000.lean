module

public import DiskCovering.Exact.Interval.IntervalCheckRow
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block000
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block001

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

namespace SC000

def rows : Array IntervalCheckRow.Row := #[
  .subset sb0 sb0,
  .subset sb1 sb1,
  .subset sb2 sb2,
  .subset sb3 sb3,
  .subset sb4 sb4,
  .subset sb5 sb5,
  .subset sb6 sb6,
  .subset sb7 sb7,
  .mul sb0 sb0 sb8,
  .add sb8 sb0 sb9,
  .subset sb10 sb10,
  .add sb9 sb10 sb11,
  .subset sb12 sb12,
  .mul sb12 sb1 sb13,
  .mul sb13 sb1 sb14,
  .add sb10 sb14 sb15,
  .subset sb16 sb16,
  .add sb0 sb16 sb17,
  .mul sb0 sb17 sb18,
  .inv sb11 sb19,
  .mul sb18 sb19 sb20,
  .mul sb17 sb19 sb21,
  .neg sb20 sb22]

end SC000

end DiskCovering.N27.Upper.StressChart.Circuit
