module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Data.Case27
public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

@[expose] public section

/-! Generated exact value certificates on the unchanged endpoint and
retained-root intervals. No interval is subdivided by this generator. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case27
open DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

def nearValueCertificates : List Certificate := [
  (.div (.add (.mul (.rat (123 / 50)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (756656030853 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(222661642096308481 / 500000000000000000), (445323284192616963 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-121 / 100))) (.rat 2))))))) (.add (.rat (121 / 100)) (.div (.add .variable (.rat (-121 / 100))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (171027685291 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (234777048719 / 500000000000) (.div (.add (.rat 1) (.sqrt ⟨0, (1 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-121 / 100))) (.rat 2))))))) (.add (.rat (121 / 100)) (.div (.add .variable (.rat (-121 / 100))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (140447921533 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (627555777387 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(275002174753110173 / 1000000000000000000), (27500219655652963 / 100000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-121 / 100))) (.rat 2))))))) (.add (.rat (121 / 100)) (.div (.add .variable (.rat (-121 / 100))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (153213806927 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (295490678307 / 500000000000) (.div (.add (.rat 1) (.sqrt ⟨(43592637436323291 / 200000000000000000), (108981607553027269 / 500000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-121 / 100))) (.rat 2))))))) (.add (.rat (121 / 100)) (.div (.add .variable (.rat (-121 / 100))) (.rat 2)))))) (.mul (.rat 2) .pi))
]

def farValueCertificates : List Certificate := [
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (2401705704587 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-1888799 / 250000))) (.mul (.rat (601 / 250)) (.add .variable (.rat (-1))))))) (.asin (20935413333 / 40000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (25263251653 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1468827901411 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-1888799 / 250000))) (.mul (.rat (601 / 250)) (.add .variable (.rat (-1))))))) (.asin (88853283117 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (185817988757 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (2040072006871 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-1888799 / 250000))) (.mul (.rat (601 / 250)) (.add .variable (.rat (-1))))))) (.asin (1834912057 / 4000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (109755135893 / 500000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (93667846989 / 50000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-1888799 / 250000))) (.mul (.rat (601 / 250)) (.add .variable (.rat (-1))))))) (.asin (427165442741 / 1000000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi))
]

def nearCeiling : ℚ := (154866937197 / 1000000000000)
def farCeiling : ℚ := (33949982761 / 62500000000)

attribute [irreducible] nearValueCertificates farValueCertificates

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case27
