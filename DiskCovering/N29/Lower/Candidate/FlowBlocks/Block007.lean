module

public import DiskCovering.N29.Lower.Candidate.FlowBlocks.Kernel
meta import DiskCovering.N29.Lower.Candidate.FlowBlocks.Kernel

@[expose] public section
namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block091

private theorem superOK :
    DiskCovering.N29.Lower.NativeKernel.Flow.checkPackedRange cachedRowsNative 69888 74613 = true := by
  native_decide

theorem superChecked : sparseSchurRange 69888 74613 = true :=
  sparseSchurRange_of_native superOK

theorem checked : sparseSchurRange 69888 70656 = true :=
  sparseSchurRange_sub superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block091

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block092

theorem checked : sparseSchurRange 70656 71424 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block091.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block092

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block093

theorem checked : sparseSchurRange 71424 72192 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block091.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block093

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block094

theorem checked : sparseSchurRange 72192 72960 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block091.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block094

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block095

theorem checked : sparseSchurRange 72960 73728 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block091.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block095

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block096

theorem checked : sparseSchurRange 73728 74496 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block091.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block096

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block097

theorem checked : sparseSchurRange 74496 74613 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block091.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block097
