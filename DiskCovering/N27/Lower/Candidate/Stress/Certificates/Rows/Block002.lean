module

public import DiskCovering.Exact.Interval.IntervalCheckRow
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block000
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block002
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block003

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

namespace SC002

def rows : Array IntervalCheckRow.Row := #[
  .mul sb44 sb46 sb47,
  .mul sb16 sb3 sb48,
  .mul sb48 sb46 sb49,
  .mul sb12 sb2 sb50,
  .mul sb50 sb2 sb51,
  .neg sb51 sb52,
  .add sb10 sb52 sb53,
  .add sb10 sb51 sb54,
  .inv sb54 sb55,
  .mul sb53 sb55 sb56,
  .mul sb16 sb2 sb57,
  .mul sb57 sb55 sb58,
  .add sb21 sb56 sb59,
  .mul sb4 sb47 sb60,
  .add sb10 sb60 sb61,
  .mul sb4 sb49 sb62,
  .mul sb61 sb61 sb63,
  .mul sb12 sb62 sb64,
  .mul sb64 sb62 sb65,
  .add sb63 sb65 sb66,
  .mul sb16 sb61 sb67,
  .mul sb67 sb61 sb68,
  .inv sb66 sb69]

end SC002

end DiskCovering.N27.Upper.StressChart.Circuit
