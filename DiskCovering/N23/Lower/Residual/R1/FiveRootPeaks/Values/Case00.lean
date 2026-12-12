module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Data.Case00
public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

@[expose] public section

/-! Generated exact value certificates on the unchanged endpoint and
retained-root intervals. No interval is subdivided by this generator. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case00
open DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

def nearValueCertificates : List Certificate := [
  (.div (.add (.mul (.rat (123 / 50)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (603955128303 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(141977728337085167 / 1000000000000000000), (8873608021067823 / 62500000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1021 / 1000))) (.rat 2))))))) (.add (.rat (1021 / 1000)) (.div (.add .variable (.rat (-1021 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (57615786149 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (25880495359 / 50000000000) (.div (.add (.rat 1) (.sqrt ⟨0, (1 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1021 / 1000))) (.rat 2))))))) (.add (.rat (1021 / 1000)) (.div (.add .variable (.rat (-1021 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (24583612477 / 500000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (561496427423 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(74604587063704829 / 1000000000000000000), (37302297567268717 / 500000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1021 / 1000))) (.rat 2))))))) (.add (.rat (1021 / 1000)) (.div (.add .variable (.rat (-1021 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (10124472771 / 200000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (11154263977 / 20000000000) (.div (.add (.rat 1) (.sqrt ⟨(3418518189900583 / 50000000000000000), (34185186304356937 / 500000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1021 / 1000))) (.rat 2))))))) (.add (.rat (1021 / 1000)) (.div (.add .variable (.rat (-1021 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi))
]

def farValueCertificates : List Certificate := [
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (773621657053 / 250000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-8))) (.mul (.rat 2) (.add .variable (.rat (-1))))))) (.asin (20935413333 / 40000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (25263251653 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1525818341533 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-8))) (.mul (.rat 2) (.add .variable (.rat (-1))))))) (.asin (88853283117 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (25494805297 / 250000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (2695569613421 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-8))) (.mul (.rat 2) (.add .variable (.rat (-1))))))) (.asin (101015236079 / 200000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (17380334871 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (2337652206857 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-8))) (.mul (.rat 2) (.add .variable (.rat (-1))))))) (.asin (233814550561 / 500000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi))
]

def nearCeiling : ℚ := (54307470451 / 500000000000)
def farCeiling : ℚ := (4714021161 / 8000000000)

attribute [irreducible] nearValueCertificates farValueCertificates

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case00
