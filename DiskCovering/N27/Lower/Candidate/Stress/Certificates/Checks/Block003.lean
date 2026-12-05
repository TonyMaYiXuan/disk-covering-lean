module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Block003
meta import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Block003
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
meta import DiskCovering.Exact.Certificate.CheckedArrayBlocks

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

namespace SC003

theorem checked : IndexedBlocks.checkArrayBlock IntervalCheckRow.check 24 (some rows) = true := by
  native_decide

def block : IndexedBlocks.CheckedArrayBlock IntervalCheckRow.check 24 :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem sound (i : Fin 24) : IntervalCheckRow.Condition (block.get i) :=
  IntervalCheckRow.sound (block.get_check i)

end SC003

end DiskCovering.N27.Upper.StressChart.Circuit
