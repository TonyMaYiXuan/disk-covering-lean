module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Data.Case13
public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

@[expose] public section

/-! Generated exact value certificates on the unchanged endpoint and
retained-root intervals. No interval is subdivided by this generator. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case13
open DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

def nearValueCertificates : List Certificate := [
  (.div (.add (.mul (.rat (123 / 50)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (178841427709 / 250000000000) (.div (.add (.rat 1) (.sqrt ⟨(44373830813093913 / 125000000000000000), (70998129300950261 / 200000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1131 / 1000))) (.rat 2))))))) (.add (.rat (1131 / 1000)) (.div (.add .variable (.rat (-1131 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (17444053193 / 125000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (97691256821 / 200000000000) (.div (.add (.rat 1) (.sqrt ⟨0, (1 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1131 / 1000))) (.rat 2))))))) (.add (.rat (1131 / 1000)) (.div (.add .variable (.rat (-1131 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (115896918207 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (76213776631 / 125000000000) (.div (.add (.rat 1) (.sqrt ⟨(207777333968801643 / 1000000000000000000), (51944338061199329 / 250000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1131 / 1000))) (.rat 2))))))) (.add (.rat (1131 / 1000)) (.div (.add .variable (.rat (-1131 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (124447887211 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (585860869331 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(10637418182792701 / 62500000000000000), (10637419587554863 / 62500000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1131 / 1000))) (.rat 2))))))) (.add (.rat (1131 / 1000)) (.div (.add .variable (.rat (-1131 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi))
]

def farValueCertificates : List Certificate := [
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (2545723768479 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-1933031 / 250000))) (.mul (.rat (563 / 250)) (.add .variable (.rat (-1))))))) (.asin (20935413333 / 40000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (25263251653 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (372345730263 / 250000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-1933031 / 250000))) (.mul (.rat (563 / 250)) (.add .variable (.rat (-1))))))) (.asin (88853283117 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (86349459229 / 500000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1086510427019 / 500000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-1933031 / 250000))) (.mul (.rat (563 / 250)) (.add .variable (.rat (-1))))))) (.asin (117100164941 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (210594806343 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1985085183503 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-1933031 / 250000))) (.mul (.rat (563 / 250)) (.add .variable (.rat (-1))))))) (.asin (109186228403 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi))
]

def nearCeiling : ℚ := (71207245059 / 500000000000)
def farCeiling : ℚ := (138906463121 / 250000000000)

attribute [irreducible] nearValueCertificates farValueCertificates

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case13
