module

public import DiskCovering.Exact.Interval.IntervalCheckRow
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block000
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block001
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block002
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block004
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block007

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

namespace SC009

def rows : Array IntervalCheckRow.Row := #[
  .mul sb117 sb30 sb117,
  .mul sb10 sb30 sb30,
  .add sb30 sb117 sb30,
  .mul sb117 sb58 sb117,
  .mul sb10 sb58 sb58,
  .add sb58 sb117 sb58,
  .mul sb10 sb107 sb107,
  .add sb117 sb107 sb107,
  .subset sb31 sb31,
  .mul sb31 sb61 sb157,
  .add sb107 sb157 sb158,
  .mul sb10 sb111 sb111,
  .add sb117 sb111 sb111,
  .mul sb31 sb62 sb159,
  .add sb111 sb159 sb160,
  .subset sb161 sb161,
  .mul sb161 sb158 sb162,
  .mul sb117 sb160 sb117,
  .add sb162 sb117 sb162,
  .mul sb117 sb158 sb117,
  .subset sb163 sb163,
  .mul sb163 sb160 sb164,
  .add sb117 sb164 sb164,
  .add sb164 sb117 sb164]

end SC009

end DiskCovering.N27.Upper.StressChart.Circuit
