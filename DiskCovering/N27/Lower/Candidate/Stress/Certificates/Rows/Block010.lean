module

public import DiskCovering.Exact.Interval.IntervalCheckRow
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block000
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block001
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block003
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block004
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block007

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

namespace SC010

def rows : Array IntervalCheckRow.Row := #[
  .mul sb16 sb158 sb165,
  .add sb165 sb117 sb165,
  .subset sb166 sb166,
  .mul sb166 sb160 sb167,
  .add sb117 sb167 sb167,
  .add sb167 sb117 sb167,
  .neg sb103 sb168,
  .add sb117 sb168 sb168,
  .mul sb31 sb85 sb169,
  .add sb107 sb169 sb170,
  .mul sb31 sb86 sb171,
  .add sb111 sb171 sb172,
  .mul sb117 sb170 sb117,
  .mul sb117 sb172 sb117,
  .mul sb161 sb170 sb173,
  .add sb173 sb117 sb173,
  .mul sb163 sb172 sb174,
  .add sb117 sb174 sb174,
  .add sb174 sb117 sb174,
  .mul sb16 sb170 sb175,
  .add sb175 sb117 sb175,
  .mul sb166 sb172 sb176,
  .add sb117 sb176 sb176]

end SC010

end DiskCovering.N27.Upper.StressChart.Circuit
