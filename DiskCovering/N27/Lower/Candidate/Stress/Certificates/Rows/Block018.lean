module

public import DiskCovering.Exact.Interval.IntervalCheckRow
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block000
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block001
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block003
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block004
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block007
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block011

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

namespace SC018

def rows : Array IntervalCheckRow.Row := #[
  .add sb249 sb117 sb249,
  .mul sb166 sb248 sb250,
  .add sb117 sb250 sb250,
  .add sb250 sb117 sb250,
  .mul sb16 sb247 sb251,
  .add sb251 sb117 sb251,
  .mul sb10 sb100 sb100,
  .add sb117 sb100 sb100,
  .add sb100 sb177 sb252,
  .mul sb10 sb102 sb102,
  .add sb117 sb102 sb102,
  .mul sb31 sb82 sb253,
  .add sb102 sb253 sb254,
  .mul sb117 sb252 sb117,
  .mul sb117 sb254 sb117,
  .mul sb161 sb252 sb255,
  .add sb255 sb117 sb255,
  .mul sb163 sb254 sb256,
  .add sb117 sb256 sb256,
  .add sb256 sb117 sb256,
  .mul sb16 sb252 sb257,
  .add sb257 sb117 sb257,
  .mul sb166 sb254 sb258]

end SC018

end DiskCovering.N27.Upper.StressChart.Circuit
