module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Part01
meta import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Part01
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
meta import DiskCovering.Exact.Certificate.CheckedArrayBlocks

@[expose] public section

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit

namespace SC022
open Rows.Upper.StressChart.Circuit.SC022 (rows)

theorem checked : Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 24 (some rows) = true := by
  native_decide

def block : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 24 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem sound (i : Fin 24) : Exact.Interval.IntervalCheckRow.Condition (block.get i) :=
  Exact.Interval.IntervalCheckRow.sound (block.get_check i)

end SC022

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Upper.StressChart.Circuit
end
