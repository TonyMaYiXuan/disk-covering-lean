module

public import DiskCovering.N29.Lower.Candidate.FlowBlocks.Kernel
meta import DiskCovering.N29.Lower.Candidate.FlowBlocks.Kernel

@[expose] public section
namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block026

private theorem superOK :
    DiskCovering.N29.Lower.NativeKernel.Flow.checkPackedRange cachedRowsNative 19968 29952 = true := by
  native_decide

theorem superChecked : sparseSchurRange 19968 29952 = true :=
  sparseSchurRange_of_native superOK

theorem checked : sparseSchurRange 19968 20736 = true :=
  sparseSchurRange_sub superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block026

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block027

theorem checked : sparseSchurRange 20736 21504 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block026.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block027

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block028

theorem checked : sparseSchurRange 21504 22272 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block026.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block028

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block029

theorem checked : sparseSchurRange 22272 23040 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block026.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block029

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block030

theorem checked : sparseSchurRange 23040 23808 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block026.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block030

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block031

theorem checked : sparseSchurRange 23808 24576 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block026.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block031

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block032

theorem checked : sparseSchurRange 24576 25344 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block026.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block032

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block033

theorem checked : sparseSchurRange 25344 26112 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block026.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block033

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block034

theorem checked : sparseSchurRange 26112 26880 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block026.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block034

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block035

theorem checked : sparseSchurRange 26880 27648 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block026.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block035

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block036

theorem checked : sparseSchurRange 27648 28416 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block026.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block036

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block037

theorem checked : sparseSchurRange 28416 29184 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block026.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block037

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block038

theorem checked : sparseSchurRange 29184 29952 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block026.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block038
