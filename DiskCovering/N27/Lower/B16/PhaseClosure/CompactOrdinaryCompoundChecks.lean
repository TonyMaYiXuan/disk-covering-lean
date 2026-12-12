module

public import DiskCovering.N27.Lower.B16.PhaseClosure.CompactOrdinaryCompoundData
meta import DiskCovering.N27.Lower.B16.PhaseClosure.CompactOrdinaryCompoundData
public import DiskCovering.N27.Lower.Residual.PhaseBatchReplay.Kernel
meta import DiskCovering.N27.Lower.Residual.PhaseBatchReplay.Kernel

@[expose] public section

namespace DiskCovering.N27.Lower.B16.PhaseClosure.CompactOrdinaryCompoundData
open DiskCovering.N27.Root (upperRadiusQ)

open Elimination.Residual DiskCovering.N27.Lower.Residual

theorem format_checked : ∀ i, (parsed i).isSome = true := by native_decide

theorem replayed : ∀ i, Residual.PhaseBatchReplay.check (packed i) (upperRadiusQ^2) = true := by native_decide

theorem source_identity : ∀ i, (packed i).source = b16CompoundReference := by native_decide

theorem physical_identity : ∀ i, (packed i).physical.data = Elimination.Residual.B16CompoundCover.alternative i := by native_decide

theorem augmentation_identity : ∀ i, (packed i).augmentation = (packed 0).augmentation := by native_decide

end DiskCovering.N27.Lower.B16.PhaseClosure.CompactOrdinaryCompoundData
