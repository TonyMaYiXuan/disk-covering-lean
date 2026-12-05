module

public import DiskCovering.Exact.Interval.IntervalCheckRow
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block000
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block001
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block003
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block004
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block007
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block008
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Block009

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

namespace SC013

def rows : Array IntervalCheckRow.Row := #[
  .add sb105 sb195 sb196,
  .mul sb117 sb196 sb117,
  .mul sb117 sb109 sb117,
  .mul sb161 sb196 sb197,
  .add sb197 sb117 sb197,
  .mul sb16 sb196 sb198,
  .add sb198 sb117 sb198,
  .mul sb166 sb109 sb199,
  .add sb117 sb199 sb199,
  .add sb199 sb117 sb199,
  .subset sb200 sb200,
  .mul sb200 sb112 sb201,
  .add sb117 sb201 sb201,
  .subset sb24 sb24,
  .mul sb24 sb83 sb202,
  .add sb201 sb202 sb203,
  .mul sb117 sb203 sb117,
  .mul sb10 sb203 sb203,
  .mul sb12 sb203 sb204,
  .add sb203 sb204 sb205,
  .add sb205 sb117 sb205,
  .mul sb31 sb203 sb206,
  .subset sb207 sb207,
  .mul sb207 sb203 sb208]

end SC013

end DiskCovering.N27.Upper.StressChart.Circuit
