module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Data.Case22
public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

@[expose] public section

/-! Generated exact value certificates on the unchanged endpoint and
retained-root intervals. No interval is subdivided by this generator. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case22
open DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

def nearValueCertificates : List Certificate := [
  (.div (.add (.mul (.rat (123 / 50)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (370390604047 / 500000000000) (.div (.add (.rat 1) (.sqrt ⟨(204683446120518563 / 500000000000000000), (409366892241037127 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-147 / 125))) (.rat 2))))))) (.add (.rat (147 / 125)) (.div (.add .variable (.rat (-147 / 125))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (39703458989 / 250000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (238749198357 / 500000000000) (.div (.add (.rat 1) (.sqrt ⟨0, (1 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-147 / 125))) (.rat 2))))))) (.add (.rat (147 / 125)) (.div (.add .variable (.rat (-147 / 125))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (32745908259 / 250000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (310308370827 / 500000000000) (.div (.add (.rat 1) (.sqrt ⟨(30919177627423403 / 125000000000000000), (123676720739702677 / 500000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-147 / 125))) (.rat 2))))))) (.add (.rat (147 / 125)) (.div (.add .variable (.rat (-147 / 125))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (71014443183 / 500000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (294653050903 / 500000000000) (.div (.add (.rat 1) (.sqrt ⟨(9917224638960551 / 50000000000000000), (7933780743592687 / 40000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-147 / 125))) (.rat 2))))))) (.add (.rat (147 / 125)) (.div (.add .variable (.rat (-147 / 125))) (.rat 2)))))) (.mul (.rat 2) .pi))
]

def farValueCertificates : List Certificate := [
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1227804003801 / 500000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7628759 / 1000000))) (.mul (.rat (1171 / 500)) (.add .variable (.rat (-1))))))) (.asin (20935413333 / 40000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (25263251653 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (295420568697 / 200000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7628759 / 1000000))) (.mul (.rat (1171 / 500)) (.add .variable (.rat (-1))))))) (.asin (88853283117 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (36223690719 / 200000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1044650292227 / 500000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7628759 / 1000000))) (.mul (.rat (1171 / 500)) (.add .variable (.rat (-1))))))) (.asin (462324593301 / 1000000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (108155433893 / 500000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (478754150593 / 250000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7628759 / 1000000))) (.mul (.rat (1171 / 500)) (.add .variable (.rat (-1))))))) (.asin (430736833431 / 1000000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi))
]

def nearCeiling : ℚ := (37514271537 / 250000000000)
def farCeiling : ℚ := (273963587029 / 500000000000)

attribute [irreducible] nearValueCertificates farValueCertificates

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case22
