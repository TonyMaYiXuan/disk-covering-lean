module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Data.Case14
public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

@[expose] public section

/-! Generated exact value certificates on the unchanged endpoint and
retained-root intervals. No interval is subdivided by this generator. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case14
open DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

def nearValueCertificates : List Certificate := [
  (.div (.add (.mul (.rat (123 / 50)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (89811576461 / 125000000000) (.div (.add (.rat 1) (.sqrt ⟨(72301164131091287 / 200000000000000000), (90376455163864109 / 250000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-142 / 125))) (.rat 2))))))) (.add (.rat (142 / 125)) (.div (.add .variable (.rat (-142 / 125))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (141905934187 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (121803191179 / 250000000000) (.div (.add (.rat 1) (.sqrt ⟨0, (1 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-142 / 125))) (.rat 2))))))) (.add (.rat (142 / 125)) (.div (.add .variable (.rat (-142 / 125))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (117752083063 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (152760921989 / 250000000000) (.div (.add (.rat 1) (.sqrt ⟨(212382861081778217 / 1000000000000000000), (13273929976811327 / 62500000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-142 / 125))) (.rat 2))))))) (.add (.rat (142 / 125)) (.div (.add .variable (.rat (-142 / 125))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (31648055441 / 250000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (586339285257 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(173491028112359037 / 1000000000000000000), (173491050995048251 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-142 / 125))) (.rat 2))))))) (.add (.rat (142 / 125)) (.div (.add .variable (.rat (-142 / 125))) (.rat 2)))))) (.mul (.rat 2) .pi))
]

def farValueCertificates : List Certificate := [
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (2534848146999 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7720839 / 1000000))) (.mul (.rat (1131 / 500)) (.add .variable (.rat (-1))))))) (.asin (20935413333 / 40000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (25263251653 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1488001745961 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7720839 / 1000000))) (.mul (.rat (1131 / 500)) (.add .variable (.rat (-1))))))) (.asin (88853283117 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (173755346273 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (2162821021769 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7720839 / 1000000))) (.mul (.rat (1131 / 500)) (.add .variable (.rat (-1))))))) (.asin (467662790779 / 1000000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (52827268563 / 250000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (4941534367 / 2500000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7720839 / 1000000))) (.mul (.rat (1131 / 500)) (.add .variable (.rat (-1))))))) (.asin (436017938993 / 1000000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi))
]

def nearCeiling : ℚ := (71676527769 / 500000000000)
def farCeiling : ℚ := (554712290951 / 1000000000000)

attribute [irreducible] nearValueCertificates farValueCertificates

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case14
