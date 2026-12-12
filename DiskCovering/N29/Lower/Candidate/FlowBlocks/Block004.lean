module

public import DiskCovering.N29.Lower.Candidate.FlowBlocks.Kernel
meta import DiskCovering.N29.Lower.Candidate.FlowBlocks.Kernel

@[expose] public section
namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block052

private theorem superOK :
    DiskCovering.N29.Lower.NativeKernel.Flow.checkPackedRange cachedRowsNative 39936 49920 = true := by
  native_decide

theorem superChecked : sparseSchurRange 39936 49920 = true :=
  sparseSchurRange_of_native superOK

theorem checked : sparseSchurRange 39936 40704 = true :=
  sparseSchurRange_sub superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block052

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block053

theorem checked : sparseSchurRange 40704 41472 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block052.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block053

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block054

theorem checked : sparseSchurRange 41472 42240 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block052.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block054

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block055

theorem checked : sparseSchurRange 42240 43008 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block052.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block055

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block056

theorem checked : sparseSchurRange 43008 43776 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block052.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block056

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block057

theorem checked : sparseSchurRange 43776 44544 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block052.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block057

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block058

theorem checked : sparseSchurRange 44544 45312 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block052.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block058

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block059

theorem checked : sparseSchurRange 45312 46080 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block052.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block059

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block060

theorem checked : sparseSchurRange 46080 46848 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block052.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block060

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block061

theorem checked : sparseSchurRange 46848 47616 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block052.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block061

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block062

theorem checked : sparseSchurRange 47616 48384 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block052.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block062

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block063

theorem checked : sparseSchurRange 48384 49152 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block052.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block063

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block064

theorem checked : sparseSchurRange 49152 49920 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block052.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block064
