module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Data.Case17
public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

@[expose] public section

/-! Generated exact value certificates on the unchanged endpoint and
retained-root intervals. No interval is subdivided by this generator. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case17
open DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

def nearValueCertificates : List Certificate := [
  (.div (.add (.mul (.rat (123 / 50)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (363692192357 / 500000000000) (.div (.add (.rat 1) (.sqrt ⟨(190141891855474759 / 500000000000000000), (380283783710949519 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1151 / 1000))) (.rat 2))))))) (.add (.rat (1151 / 1000)) (.div (.add .variable (.rat (-1151 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (148621916207 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (483521712383 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨0, (1 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1151 / 1000))) (.rat 2))))))) (.add (.rat (1151 / 1000)) (.div (.add .variable (.rat (-1151 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (123027563777 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (307422978471 / 500000000000) (.div (.add (.rat 1) (.sqrt ⟨(225861429770689771 / 1000000000000000000), (28232681135642201 / 125000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1151 / 1000))) (.rat 2))))))) (.add (.rat (1151 / 1000)) (.div (.add .variable (.rat (-1151 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (132717277639 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (587614374097 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(91546845144136103 / 500000000000000000), (183093714332821069 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1151 / 1000))) (.rat 2))))))) (.add (.rat (1151 / 1000)) (.div (.add .variable (.rat (-1151 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi))
]

def farValueCertificates : List Certificate := [
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (625906223327 / 250000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-1921671 / 250000))) (.mul (.rat (573 / 250)) (.add .variable (.rat (-1))))))) (.asin (20935413333 / 40000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (25263251653 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (741941941457 / 500000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-1921671 / 250000))) (.mul (.rat (573 / 250)) (.add .variable (.rat (-1))))))) (.asin (88853283117 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (88362508451 / 500000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (2133685660287 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-1921671 / 250000))) (.mul (.rat (573 / 250)) (.add .variable (.rat (-1))))))) (.asin (232775811869 / 500000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (53330620563 / 250000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (976154045107 / 500000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-1921671 / 250000))) (.mul (.rat (573 / 250)) (.add .variable (.rat (-1))))))) (.asin (433933329777 / 1000000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi))
]

def nearCeiling : ℚ := (146023667771 / 1000000000000)
def farCeiling : ℚ := (552064629261 / 1000000000000)

attribute [irreducible] nearValueCertificates farValueCertificates

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case17
