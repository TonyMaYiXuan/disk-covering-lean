module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Data.Case16
public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

@[expose] public section

/-! Generated exact value certificates on the unchanged endpoint and
retained-root intervals. No interval is subdivided by this generator. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case16
open DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

def nearValueCertificates : List Certificate := [
  (.div (.add (.mul (.rat (123 / 50)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (724498066639 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(374145903213709531 / 1000000000000000000), (93536475803427383 / 250000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-573 / 500))) (.rat 2))))))) (.add (.rat (573 / 500)) (.div (.add .variable (.rat (-573 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (146437919867 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (242372766969 / 500000000000) (.div (.add (.rat 1) (.sqrt ⟨0, (1 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-573 / 500))) (.rat 2))))))) (.add (.rat (573 / 500)) (.div (.add .variable (.rat (-573 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (121314968053 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (306804886401 / 500000000000) (.div (.add (.rat 1) (.sqrt ⟨(22142197434149669 / 100000000000000000), (44284398681504951 / 200000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-573 / 500))) (.rat 2))))))) (.add (.rat (573 / 500)) (.div (.add .variable (.rat (-573 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (26144898073 / 200000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (587214137061 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(89967739544138719 / 500000000000000000), (89967751377369723 / 500000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-573 / 500))) (.rat 2))))))) (.add (.rat (573 / 500)) (.div (.add .variable (.rat (-573 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi))
]

def farValueCertificates : List Certificate := [
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (2513811071213 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7698119 / 1000000))) (.mul (.rat (1141 / 500)) (.add .variable (.rat (-1))))))) (.asin (20935413333 / 40000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (25263251653 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (185656535791 / 125000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7698119 / 1000000))) (.mul (.rat (1141 / 500)) (.add .variable (.rat (-1))))))) (.asin (88853283117 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (87883148373 / 500000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1071583409759 / 500000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7698119 / 1000000))) (.mul (.rat (1141 / 500)) (.add .variable (.rat (-1))))))) (.asin (233119612761 / 500000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (212671705909 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1960234106481 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7698119 / 1000000))) (.mul (.rat (1141 / 500)) (.add .variable (.rat (-1))))))) (.asin (86922591523 / 200000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi))
]

def nearCeiling : ℚ := (14515640549 / 100000000000)
def farCeiling : ℚ := (276466159693 / 500000000000)

attribute [irreducible] nearValueCertificates farValueCertificates

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case16
