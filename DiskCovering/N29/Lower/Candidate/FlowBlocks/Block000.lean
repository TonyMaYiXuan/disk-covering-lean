module

public import DiskCovering.N29.Lower.Candidate.FlowBlocks.Kernel
meta import DiskCovering.N29.Lower.Candidate.FlowBlocks.Kernel

@[expose] public section
namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block000

private theorem superOK :
    DiskCovering.N29.Lower.NativeKernel.Flow.checkPackedRange cachedRowsNative 0 9984 = true := by
  native_decide

theorem superChecked : sparseSchurRange 0 9984 = true :=
  sparseSchurRange_of_native superOK

theorem checked : sparseSchurRange 0 768 = true :=
  sparseSchurRange_sub superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block000

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block001

theorem checked : sparseSchurRange 768 1536 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block000.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block001

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block002

theorem checked : sparseSchurRange 1536 2304 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block000.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block002

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block003

theorem checked : sparseSchurRange 2304 3072 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block000.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block003

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block004

theorem checked : sparseSchurRange 3072 3840 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block000.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block004

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block005

theorem checked : sparseSchurRange 3840 4608 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block000.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block005

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block006

theorem checked : sparseSchurRange 4608 5376 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block000.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block006

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block007

theorem checked : sparseSchurRange 5376 6144 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block000.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block007

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block008

theorem checked : sparseSchurRange 6144 6912 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block000.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block008

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block009

theorem checked : sparseSchurRange 6912 7680 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block000.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block009

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block010

theorem checked : sparseSchurRange 7680 8448 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block000.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block010

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block011

theorem checked : sparseSchurRange 8448 9216 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block000.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block011

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block012

theorem checked : sparseSchurRange 9216 9984 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block000.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block012
