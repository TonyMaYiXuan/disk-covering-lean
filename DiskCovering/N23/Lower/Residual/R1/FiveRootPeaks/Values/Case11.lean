module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Data.Case11
public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

@[expose] public section

/-! Generated exact value certificates on the unchanged endpoint and
retained-root intervals. No interval is subdivided by this generator. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case11
open DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

def nearValueCertificates : List Certificate := [
  (.div (.add (.mul (.rat (123 / 50)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (354420668957 / 500000000000) (.div (.add (.rat 1) (.sqrt ⟨(21345800650211499 / 62500000000000000), (68306562080676797 / 200000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1121 / 1000))) (.rat 2))))))) (.add (.rat (1121 / 1000)) (.div (.add .variable (.rat (-1121 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (33663643807 / 250000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (98192682243 / 200000000000) (.div (.add (.rat 1) (.sqrt ⟨0, (1 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1121 / 1000))) (.rat 2))))))) (.add (.rat (1121 / 1000)) (.div (.add .variable (.rat (-1121 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (28006300429 / 250000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (30346605403 / 50000000000) (.div (.add (.rat 1) (.sqrt ⟨(3967547998666979 / 20000000000000000), (9918870882052011 / 50000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1121 / 1000))) (.rat 2))))))) (.add (.rat (1121 / 1000)) (.div (.add .variable (.rat (-1121 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (119988900107 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (36550704499 / 62500000000) (.div (.add (.rat 1) (.sqrt ⟨(32691291057632849 / 200000000000000000), (81728238459906213 / 500000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1121 / 1000))) (.rat 2))))))) (.add (.rat (1121 / 1000)) (.div (.add .variable (.rat (-1121 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi))
]

def farValueCertificates : List Certificate := [
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (642065062393 / 250000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-484659 / 62500))) (.mul (.rat (279 / 125)) (.add .variable (.rat (-1))))))) (.asin (20935413333 / 40000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (25263251653 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1492158466927 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-484659 / 62500))) (.mul (.rat (279 / 125)) (.add .variable (.rat (-1))))))) (.asin (88853283117 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (17047213637 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (2194242286521 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-484659 / 62500))) (.mul (.rat (279 / 125)) (.add .variable (.rat (-1))))))) (.asin (58741739291 / 125000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (209093489773 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (2002641541249 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-484659 / 62500))) (.mul (.rat (279 / 125)) (.add .variable (.rat (-1))))))) (.asin (109563102199 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi))
]

def nearCeiling : ℚ := (28091296409 / 200000000000)
def farCeiling : ℚ := (278751854397 / 500000000000)

attribute [irreducible] nearValueCertificates farValueCertificates

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case11
