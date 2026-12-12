module

public import DiskCovering.N27.Lower.B16.OneDeep.Masks.GraphChecks.Part00
public import DiskCovering.N27.Lower.B16.OneDeep.Masks.GraphChecks.Part01
public import DiskCovering.N27.Lower.B16.OneDeep.Masks.WordChecks.Part00
public import DiskCovering.N27.Lower.B16.OneDeep.Masks.WordChecks.Part01

@[expose] public section

section
open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B16.OneDeep.Masks.Classification.B16OneDeepMasks.GraphChecks

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B16.OneDeep.Masks.Classification.B16OneDeepMasks.actual.check 0 2002 :=
  (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B16.OneDeep.Masks.GraphChecks.Classification.B16OneDeepMasks.Group000.valid DiskCovering.N27.Lower.B16.OneDeep.Masks.GraphChecks.Classification.B16OneDeepMasks.Group001.valid) (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B16.OneDeep.Masks.GraphChecks.Classification.B16OneDeepMasks.Group002.valid DiskCovering.N27.Lower.B16.OneDeep.Masks.GraphChecks.Classification.B16OneDeepMasks.Group003.valid))

theorem each (i : Fin 2002) : DiskCovering.N27.Lower.B16.OneDeep.Masks.Classification.B16OneDeepMasks.actual.check i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Lower.B16.OneDeep.Masks.Classification.B16OneDeepMasks.GraphChecks
end

section
open DiskCovering.N27.Lower.Residual.Posterior.Product

namespace DiskCovering.N27.Lower.B16.OneDeep.Masks.Classification.B16OneDeepMasks.WordChecks

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B16.OneDeep.Masks.Classification.B16OneDeepMasks.actual.gate 0 3522 :=
  (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B16.OneDeep.Masks.WordChecks.Classification.B16OneDeepMasks.Group000.valid (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B16.OneDeep.Masks.WordChecks.Classification.B16OneDeepMasks.Group001.valid DiskCovering.N27.Lower.B16.OneDeep.Masks.WordChecks.Classification.B16OneDeepMasks.Group002.valid)) (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B16.OneDeep.Masks.WordChecks.Classification.B16OneDeepMasks.Group003.valid DiskCovering.N27.Lower.B16.OneDeep.Masks.WordChecks.Classification.B16OneDeepMasks.Group004.valid) (Residual.Posterior.Product.Ranges.append DiskCovering.N27.Lower.B16.OneDeep.Masks.WordChecks.Classification.B16OneDeepMasks.Group005.valid DiskCovering.N27.Lower.B16.OneDeep.Masks.WordChecks.Classification.B16OneDeepMasks.Group006.valid)))

theorem each (i : Fin 3522) : DiskCovering.N27.Lower.B16.OneDeep.Masks.Classification.B16OneDeepMasks.actual.gate i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Lower.B16.OneDeep.Masks.Classification.B16OneDeepMasks.WordChecks
end
