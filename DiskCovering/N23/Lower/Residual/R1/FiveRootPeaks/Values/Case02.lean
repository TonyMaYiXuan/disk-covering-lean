module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Data.Case02
public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

@[expose] public section

/-! Generated exact value certificates on the unchanged endpoint and
retained-root intervals. No interval is subdivided by this generator. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case02
open DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

def nearValueCertificates : List Certificate := [
  (.div (.add (.mul (.rat (123 / 50)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (40571569731 / 62500000000) (.div (.add (.rat 1) (.sqrt ⟨(224951974358137843 / 1000000000000000000), (56237993589534461 / 250000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-263 / 250))) (.rat 2))))))) (.add (.rat (263 / 250)) (.div (.add .variable (.rat (-263 / 250))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (45240064203 / 500000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (509028831357 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨0, (1 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-263 / 250))) (.rat 2))))))) (.add (.rat (263 / 250)) (.div (.add .variable (.rat (-263 / 250))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (9552879887 / 125000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (581426757111 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(122833797705143523 / 1000000000000000000), (491335240191581 / 4000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-263 / 250))) (.rat 2))))))) (.add (.rat (263 / 250)) (.div (.add .variable (.rat (-263 / 250))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (3200684151 / 40000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (285903853071 / 500000000000) (.div (.add (.rat 1) (.sqrt ⟨(107320645825672491 / 1000000000000000000), (107320659978145951 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-263 / 250))) (.rat 2))))))) (.add (.rat (263 / 250)) (.div (.add .variable (.rat (-263 / 250))) (.rat 2)))))) (.mul (.rat 2) .pi))
]

def farValueCertificates : List Certificate := [
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (2804369714351 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-1980639 / 250000))) (.mul (.rat (519 / 250)) (.add .variable (.rat (-1))))))) (.asin (20935413333 / 40000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (25263251653 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (151446865099 / 100000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-1980639 / 250000))) (.mul (.rat (519 / 250)) (.add .variable (.rat (-1))))))) (.asin (88853283117 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (71735835943 / 500000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (605950913493 / 250000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-1980639 / 250000))) (.mul (.rat (519 / 250)) (.add .variable (.rat (-1))))))) (.asin (486371339997 / 1000000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (191853989633 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (2182908499061 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-1980639 / 250000))) (.mul (.rat (519 / 250)) (.add .variable (.rat (-1))))))) (.asin (453871757493 / 1000000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi))
]

def nearCeiling : ℚ := (122458179359 / 1000000000000)
def farCeiling : ℚ := (575513126363 / 1000000000000)

attribute [irreducible] nearValueCertificates farValueCertificates

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case02
