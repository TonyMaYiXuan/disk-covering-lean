module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Data.Case33
public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

@[expose] public section

/-! Generated exact value certificates on the unchanged endpoint and
retained-root intervals. No interval is subdivided by this generator. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case33
open DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

def nearValueCertificates : List Certificate := [
  (.div (.add (.mul (.rat (123 / 50)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (786993797363 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(520486575419449481 / 1000000000000000000), (260243287709724741 / 500000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1293 / 1000))) (.rat 2))))))) (.add (.rat (1293 / 1000)) (.div (.add .variable (.rat (-1293 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (97473749179 / 500000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (112817819163 / 250000000000) (.div (.add (.rat 1) (.sqrt ⟨0, (1 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1293 / 1000))) (.rat 2))))))) (.add (.rat (1293 / 1000)) (.div (.add .variable (.rat (-1293 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (39713802637 / 250000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (16033462229 / 25000000000) (.div (.add (.rat 1) (.sqrt ⟨(336863041445230993 / 1000000000000000000), (5263485402973971 / 15625000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1293 / 1000))) (.rat 2))))))) (.add (.rat (1293 / 1000)) (.div (.add .variable (.rat (-1293 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (21901957003 / 125000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (37087881377 / 62500000000) (.div (.add (.rat 1) (.sqrt ⟨(10503769332917179 / 40000000000000000), (65648566332020101 / 250000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1293 / 1000))) (.rat 2))))))) (.add (.rat (1293 / 1000)) (.div (.add .variable (.rat (-1293 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi))
]

def farValueCertificates : List Certificate := [
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (574196948587 / 250000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-115344 / 15625))) (.mul (.rat (318 / 125)) (.add .variable (.rat (-1))))))) (.asin (20935413333 / 40000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (25263251653 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1450629067437 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-115344 / 15625))) (.mul (.rat (318 / 125)) (.add .variable (.rat (-1))))))) (.asin (88853283117 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (194330233063 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (389205269299 / 200000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-115344 / 15625))) (.mul (.rat (318 / 125)) (.add .variable (.rat (-1))))))) (.asin (451796572013 / 1000000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (56318423051 / 250000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (896582124373 / 500000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-115344 / 15625))) (.mul (.rat (318 / 125)) (.add .variable (.rat (-1))))))) (.asin (105069093413 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi))
]

def nearCeiling : ℚ := (41066841763 / 250000000000)
def farCeiling : ℚ := (266897083343 / 500000000000)

attribute [irreducible] nearValueCertificates farValueCertificates

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case33
