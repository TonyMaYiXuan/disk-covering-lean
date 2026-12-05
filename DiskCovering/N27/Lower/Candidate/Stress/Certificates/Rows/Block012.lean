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

namespace SC012

def rows : Array IntervalCheckRow.Row := #[
  .mul sb163 sb184 sb186,
  .add sb117 sb186 sb186,
  .add sb186 sb117 sb186,
  .mul sb16 sb183 sb187,
  .add sb187 sb117 sb187,
  .mul sb166 sb184 sb188,
  .add sb117 sb188 sb188,
  .add sb188 sb117 sb188,
  .add sb105 sb169 sb189,
  .add sb109 sb171 sb190,
  .mul sb117 sb189 sb117,
  .mul sb117 sb190 sb117,
  .mul sb161 sb189 sb191,
  .add sb191 sb117 sb191,
  .mul sb163 sb190 sb192,
  .add sb117 sb192 sb192,
  .add sb192 sb117 sb192,
  .mul sb16 sb189 sb193,
  .add sb193 sb117 sb193,
  .mul sb166 sb190 sb194,
  .add sb117 sb194 sb194,
  .add sb194 sb117 sb194,
  .mul sb31 sb87 sb195]

end SC012

end DiskCovering.N27.Upper.StressChart.Circuit
