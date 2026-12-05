module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Block012
meta import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Block012
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
meta import DiskCovering.Exact.Certificate.CheckedArrayBlocks

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

namespace SC012

theorem checked : IndexedBlocks.checkArrayBlock IntervalCheckRow.check 23 (some rows) = true := by
  native_decide

def block : IndexedBlocks.CheckedArrayBlock IntervalCheckRow.check 23 :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem sound (i : Fin 23) : IntervalCheckRow.Condition (block.get i) :=
  IntervalCheckRow.sound (block.get_check i)

end SC012

end DiskCovering.N27.Upper.StressChart.Circuit
