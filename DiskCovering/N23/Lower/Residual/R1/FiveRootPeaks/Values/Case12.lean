module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Data.Case12
public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

@[expose] public section

/-! Generated exact value certificates on the unchanged endpoint and
retained-root intervals. No interval is subdivided by this generator. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case12
open DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

def nearValueCertificates : List Certificate := [
  (.div (.add (.mul (.rat (123 / 50)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (142430048657 / 200000000000) (.div (.add (.rat 1) (.sqrt ⟨(348335699927451543 / 1000000000000000000), (43541962490931443 / 125000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-563 / 500))) (.rat 2))))))) (.add (.rat (563 / 500)) (.div (.add .variable (.rat (-563 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (13713646041 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (244853240347 / 500000000000) (.div (.add (.rat 1) (.sqrt ⟨0, (1 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-563 / 500))) (.rat 2))))))) (.add (.rat (563 / 500)) (.div (.add .variable (.rat (-563 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (4559559081 / 40000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (608340437553 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(203110085660338577 / 1000000000000000000), (25388762957083213 / 125000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-563 / 500))) (.rat 2))))))) (.add (.rat (563 / 500)) (.div (.add .variable (.rat (-563 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (61123896437 / 500000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (117070466261 / 200000000000) (.div (.add (.rat 1) (.sqrt ⟨(166855120828726639 / 1000000000000000000), (166855142888076211 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-563 / 500))) (.rat 2))))))) (.add (.rat (563 / 500)) (.div (.add .variable (.rat (-563 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi))
]

def farValueCertificates : List Certificate := [
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (2556855928891 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7743359 / 1000000))) (.mul (.rat (1121 / 500)) (.add .variable (.rat (-1))))))) (.asin (20935413333 / 40000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (25263251653 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1490768474003 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7743359 / 1000000))) (.mul (.rat (1121 / 500)) (.add .variable (.rat (-1))))))) (.asin (88853283117 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (171605412871 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1091744485723 / 500000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7743359 / 1000000))) (.mul (.rat (1121 / 500)) (.add .variable (.rat (-1))))))) (.asin (234578651191 / 500000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (209856784633 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1993757446281 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7743359 / 1000000))) (.mul (.rat (1121 / 500)) (.add .variable (.rat (-1))))))) (.asin (218744699869 / 500000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi))
]

def nearCeiling : ℚ := (17681185529 / 125000000000)
def farCeiling : ℚ := (34784754211 / 62500000000)

attribute [irreducible] nearValueCertificates farValueCertificates

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case12
