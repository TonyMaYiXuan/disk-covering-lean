module

public import DiskCovering.N29.Lower.Candidate.FlowBlocks.Kernel
meta import DiskCovering.N29.Lower.Candidate.FlowBlocks.Kernel

@[expose] public section
namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block065

private theorem superOK :
    DiskCovering.N29.Lower.NativeKernel.Flow.checkPackedRange cachedRowsNative 49920 59904 = true := by
  native_decide

theorem superChecked : sparseSchurRange 49920 59904 = true :=
  sparseSchurRange_of_native superOK

theorem checked : sparseSchurRange 49920 50688 = true :=
  sparseSchurRange_sub superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block065

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block066

theorem checked : sparseSchurRange 50688 51456 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block065.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block066

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block067

theorem checked : sparseSchurRange 51456 52224 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block065.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block067

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block068

theorem checked : sparseSchurRange 52224 52992 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block065.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block068

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block069

theorem checked : sparseSchurRange 52992 53760 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block065.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block069

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block070

theorem checked : sparseSchurRange 53760 54528 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block065.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block070

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block071

theorem checked : sparseSchurRange 54528 55296 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block065.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block071

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block072

theorem checked : sparseSchurRange 55296 56064 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block065.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block072

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block073

theorem checked : sparseSchurRange 56064 56832 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block065.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block073

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block074

theorem checked : sparseSchurRange 56832 57600 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block065.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block074

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block075

theorem checked : sparseSchurRange 57600 58368 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block065.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block075

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block076

theorem checked : sparseSchurRange 58368 59136 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block065.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block076

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block077

theorem checked : sparseSchurRange 59136 59904 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block065.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block077
