module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Data.Case18
public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

@[expose] public section

/-! Generated exact value certificates on the unchanged endpoint and
retained-root intervals. No interval is subdivided by this generator. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case18
open DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

def nearValueCertificates : List Certificate := [
  (.div (.add (.mul (.rat (123 / 50)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (182549437069 / 250000000000) (.div (.add (.rat 1) (.sqrt ⟨(386307980004853081 / 1000000000000000000), (193153990002426541 / 500000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-289 / 250))) (.rat 2))))))) (.add (.rat (289 / 250)) (.div (.add .variable (.rat (-289 / 250))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (1884431931 / 12500000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (241152173839 / 500000000000) (.div (.add (.rat 1) (.sqrt ⟨0, (1 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-289 / 250))) (.rat 2))))))) (.add (.rat (289 / 250)) (.div (.add .variable (.rat (-289 / 250))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (62348599383 / 500000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (616052999773 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(57562731436653949 / 250000000000000000), (57562736325659813 / 250000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-289 / 250))) (.rat 2))))))) (.add (.rat (289 / 250)) (.div (.add .variable (.rat (-289 / 250))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (16833011107 / 125000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (587992052311 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(186212802511105841 / 1000000000000000000), (186212826925035017 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-289 / 250))) (.rat 2))))))) (.add (.rat (289 / 250)) (.div (.add .variable (.rat (-289 / 250))) (.rat 2)))))) (.mul (.rat 2) .pi))
]

def farValueCertificates : List Certificate := [
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (623411380979 / 250000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7675199 / 1000000))) (.mul (.rat (1151 / 500)) (.add .variable (.rat (-1))))))) (.asin (20935413333 / 40000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (25263251653 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (148251961957 / 100000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7675199 / 1000000))) (.mul (.rat (1151 / 500)) (.add .variable (.rat (-1))))))) (.asin (88853283117 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (177655000007 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (2124419356301 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7675199 / 1000000))) (.mul (.rat (1151 / 500)) (.add .variable (.rat (-1))))))) (.asin (464879039937 / 1000000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (42790864723 / 200000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (388909460063 / 200000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7675199 / 1000000))) (.mul (.rat (1151 / 500)) (.add .variable (.rat (-1))))))) (.asin (216633994269 / 500000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi))
]

def nearCeiling : ℚ := (146869472031 / 1000000000000)
def farCeiling : ℚ := (551211022269 / 1000000000000)

attribute [irreducible] nearValueCertificates farValueCertificates

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case18
