module

public import DiskCovering.Exact.Interval.IntervalCheckRow
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block000
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block001
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block002
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block003
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block004

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

namespace SC003

def rows : Array IntervalCheckRow.Row := #[
  .mul sb68 sb69 sb70,
  .add sb70 sb31 sb71,
  .mul sb67 sb62 sb72,
  .mul sb72 sb69 sb73,
  .neg sb59 sb74,
  .add sb30 sb74 sb75,
  .mul sb4 sb75 sb76,
  .add sb71 sb76 sb77,
  .neg sb73 sb78,
  .neg sb36 sb79,
  .add sb58 sb79 sb80,
  .mul sb4 sb80 sb81,
  .add sb78 sb81 sb82,
  .mul sb4 sb40 sb83,
  .mul sb4 sb20 sb84,
  .mul sb4 sb30 sb85,
  .mul sb4 sb36 sb86,
  .mul sb4 sb21 sb87,
  .mul sb77 sb71 sb88,
  .mul sb12 sb82 sb89,
  .mul sb89 sb78 sb90,
  .add sb88 sb90 sb91,
  .mul sb16 sb91 sb92,
  .mul sb77 sb77 sb93]

end SC003

end DiskCovering.N27.Upper.StressChart.Circuit
