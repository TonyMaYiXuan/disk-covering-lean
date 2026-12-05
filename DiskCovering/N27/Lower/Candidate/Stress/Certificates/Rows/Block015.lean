module

public import DiskCovering.Exact.Interval.IntervalCheckRow
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block000
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block001
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block007
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block008
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block009
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block010

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

namespace SC015

def rows : Array IntervalCheckRow.Row := #[
  .mul sb117 sb219 sb117,
  .mul sb10 sb218 sb218,
  .mul sb207 sb219 sb220,
  .add sb218 sb220 sb221,
  .add sb221 sb117 sb221,
  .mul sb16 sb218 sb222,
  .add sb222 sb117 sb222,
  .add sb114 sb195 sb223,
  .mul sb117 sb223 sb117,
  .mul sb117 sb117 sb117,
  .mul sb161 sb223 sb224,
  .add sb224 sb117 sb224,
  .mul sb16 sb223 sb225,
  .add sb225 sb117 sb225,
  .mul sb24 sb116 sb226,
  .add sb117 sb226 sb226,
  .add sb226 sb217 sb227,
  .mul sb200 sb116 sb228,
  .add sb117 sb228 sb228,
  .add sb228 sb219 sb229,
  .mul sb117 sb227 sb117,
  .mul sb117 sb229 sb117,
  .mul sb10 sb227 sb227,
  .mul sb207 sb229 sb230]

end SC015

end DiskCovering.N27.Upper.StressChart.Circuit
