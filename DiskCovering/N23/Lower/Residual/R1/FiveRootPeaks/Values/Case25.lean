module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Data.Case25
public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

@[expose] public section

/-! Generated exact value certificates on the unchanged endpoint and
retained-root intervals. No interval is subdivided by this generator. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case25
open DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

def nearValueCertificates : List Certificate := [
  (.div (.add (.mul (.rat (123 / 50)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (749950863611 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(429913979370707473 / 1000000000000000000), (214956989685353737 / 500000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-239 / 200))) (.rat 2))))))) (.add (.rat (239 / 200)) (.div (.add .variable (.rat (-239 / 200))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (165848620733 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (94604924143 / 200000000000) (.div (.add (.rat 1) (.sqrt ⟨0, (1 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-239 / 200))) (.rat 2))))))) (.add (.rat (239 / 200)) (.div (.add .variable (.rat (-239 / 200))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (68221570073 / 500000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (156152117279 / 250000000000) (.div (.add (.rat 1) (.sqrt ⟨(263004104320207977 / 1000000000000000000), (2104033004462889 / 8000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-239 / 200))) (.rat 2))))))) (.add (.rat (239 / 200)) (.div (.add .variable (.rat (-239 / 200))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (148467514941 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (147578675543 / 250000000000) (.div (.add (.rat 1) (.sqrt ⟨(209441154966743787 / 1000000000000000000), (209441181995842963 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-239 / 200))) (.rat 2))))))) (.add (.rat (239 / 200)) (.div (.add .variable (.rat (-239 / 200))) (.rat 2)))))) (.mul (.rat 2) .pi))
]

def farValueCertificates : List Certificate := [
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (606340874487 / 250000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-474291 / 62500))) (.mul (.rat (297 / 125)) (.add .variable (.rat (-1))))))) (.asin (20935413333 / 40000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (25263251653 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (294509470401 / 200000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-474291 / 62500))) (.mul (.rat (297 / 125)) (.add .variable (.rat (-1))))))) (.asin (88853283117 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (91892185727 / 500000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (128850090533 / 62500000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-474291 / 62500))) (.mul (.rat (297 / 125)) (.add .variable (.rat (-1))))))) (.asin (230151670297 / 500000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (109063089327 / 500000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1891609872457 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-474291 / 62500))) (.mul (.rat (297 / 125)) (.add .variable (.rat (-1))))))) (.asin (214365260253 / 500000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi))
]

def nearCeiling : ℚ := (76414950931 / 500000000000)
def farCeiling : ℚ := (272642276901 / 500000000000)

attribute [irreducible] nearValueCertificates farValueCertificates

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case25
