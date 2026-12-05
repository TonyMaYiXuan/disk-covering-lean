module

public import DiskCovering.Exact.Interval.IntervalCheckRow
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block000
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block002
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block003
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block004
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

namespace SC004

def rows : Array IntervalCheckRow.Row := #[
  .mul sb89 sb82 sb94,
  .add sb93 sb94 sb95,
  .inv sb95 sb96,
  .mul sb92 sb96 sb97,
  .mul sb97 sb77 sb98,
  .neg sb71 sb99,
  .add sb98 sb99 sb100,
  .mul sb97 sb82 sb101,
  .neg sb78 sb73,
  .add sb101 sb73 sb102,
  .mul sb16 sb4 sb103,
  .add sb61 sb85 sb104,
  .mul sb4 sb59 sb105,
  .neg sb105 sb106,
  .add sb104 sb106 sb107,
  .add sb62 sb86 sb108,
  .mul sb4 sb58 sb109,
  .neg sb109 sb110,
  .add sb108 sb110 sb111,
  .add sb83 sb4 sb112,
  .neg sb4 sb113,
  .add sb87 sb113 sb114,
  .neg sb84 sb115]

end SC004

end DiskCovering.N27.Upper.StressChart.Circuit
