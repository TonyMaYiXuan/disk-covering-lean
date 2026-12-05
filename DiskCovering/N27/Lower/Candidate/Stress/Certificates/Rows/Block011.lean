module

public import DiskCovering.Exact.Interval.IntervalCheckRow
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block000
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block001
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block003
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block004
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block007
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block008

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

namespace SC011

def rows : Array IntervalCheckRow.Row := #[
  .add sb176 sb117 sb176,
  .mul sb31 sb77 sb177,
  .add sb107 sb177 sb178,
  .mul sb10 sb82 sb82,
  .add sb111 sb82 sb179,
  .mul sb117 sb178 sb117,
  .mul sb117 sb179 sb117,
  .mul sb161 sb178 sb180,
  .add sb180 sb117 sb180,
  .mul sb166 sb179 sb181,
  .add sb117 sb181 sb181,
  .add sb181 sb117 sb181,
  .mul sb16 sb178 sb182,
  .add sb182 sb117 sb182,
  .mul sb10 sb105 sb105,
  .add sb117 sb105 sb105,
  .add sb105 sb157 sb183,
  .mul sb10 sb109 sb109,
  .add sb117 sb109 sb109,
  .add sb109 sb159 sb184,
  .mul sb161 sb183 sb185,
  .mul sb117 sb184 sb117,
  .add sb185 sb117 sb185,
  .mul sb117 sb183 sb117]

end SC011

end DiskCovering.N27.Upper.StressChart.Circuit
