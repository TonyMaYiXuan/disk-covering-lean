module

public import DiskCovering.Exact.Interval.IntervalCheckRow
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Part00
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Part01

@[expose] public section

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
open Bounds.Upper.StressChart.Circuit (sb10 sb117 sb162 sb164 sb165 sb167 sb173 sb174 sb175 sb176 sb187 sb192 sb193 sb249 sb250 sb251 sb255 sb256 sb257 sb258 sb31)

namespace SC022

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .mul sb31 sb175 sb173,
  .add sb117 sb173 sb173,
  .mul sb31 sb176 sb174,
  .mul sb10 sb187 sb187,
  .add sb117 sb187 sb187,
  .mul sb31 sb162 sb165,
  .add sb117 sb165 sb165,
  .mul sb10 sb192 sb192,
  .mul sb31 sb165 sb162,
  .add sb117 sb162 sb162,
  .mul sb31 sb167 sb164,
  .mul sb10 sb193 sb193,
  .add sb117 sb193 sb193,
  .mul sb10 sb249 sb249,
  .add sb117 sb249 sb249,
  .mul sb10 sb250 sb250,
  .mul sb10 sb251 sb251,
  .add sb117 sb251 sb251,
  .mul sb10 sb255 sb255,
  .add sb117 sb255 sb255,
  .mul sb10 sb256 sb256,
  .mul sb10 sb257 sb257,
  .add sb117 sb257 sb257,
  .mul sb10 sb258 sb258]

end SC022

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
end
