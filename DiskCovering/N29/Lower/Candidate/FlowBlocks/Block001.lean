module

public import DiskCovering.N29.Lower.Candidate.FlowBlocks.Kernel
meta import DiskCovering.N29.Lower.Candidate.FlowBlocks.Kernel

@[expose] public section
namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block013

private theorem superOK :
    DiskCovering.N29.Lower.NativeKernel.Flow.checkPackedRange cachedRowsNative 9984 19968 = true := by
  native_decide

theorem superChecked : sparseSchurRange 9984 19968 = true :=
  sparseSchurRange_of_native superOK

theorem checked : sparseSchurRange 9984 10752 = true :=
  sparseSchurRange_sub superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block013

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block014

theorem checked : sparseSchurRange 10752 11520 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block013.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block014

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block015

theorem checked : sparseSchurRange 11520 12288 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block013.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block015

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block016

theorem checked : sparseSchurRange 12288 13056 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block013.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block016

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block017

theorem checked : sparseSchurRange 13056 13824 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block013.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block017

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block018

theorem checked : sparseSchurRange 13824 14592 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block013.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block018

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block019

theorem checked : sparseSchurRange 14592 15360 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block013.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block019

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block020

theorem checked : sparseSchurRange 15360 16128 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block013.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block020

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block021

theorem checked : sparseSchurRange 16128 16896 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block013.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block021

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block022

theorem checked : sparseSchurRange 16896 17664 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block013.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block022

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block023

theorem checked : sparseSchurRange 17664 18432 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block013.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block023

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block024

theorem checked : sparseSchurRange 18432 19200 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block013.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block024

namespace DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block025

theorem checked : sparseSchurRange 19200 19968 = true :=
  sparseSchurRange_sub DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block013.superChecked (by decide) (by decide) (by decide)

end DiskCovering.N29.Lower.Candidate.FlowBlocks.FlowRoot.Colex.Block025
