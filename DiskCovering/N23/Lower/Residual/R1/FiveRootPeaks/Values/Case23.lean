module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Data.Case23
public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

@[expose] public section

/-! Generated exact value certificates on the unchanged endpoint and
retained-root intervals. No interval is subdivided by this generator. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case23
open DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

def nearValueCertificates : List Certificate := [
  (.div (.add (.mul (.rat (123 / 50)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (743763985647 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(415988547411321629 / 1000000000000000000), (41598854741132163 / 100000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-591 / 500))) (.rat 2))))))) (.add (.rat (591 / 500)) (.div (.add .variable (.rat (-591 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (161096498097 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (19043043639 / 40000000000) (.div (.add (.rat 1) (.sqrt ⟨0, (1 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-591 / 500))) (.rat 2))))))) (.add (.rat (591 / 500)) (.div (.add .variable (.rat (-591 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (132757834043 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (621910828359 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(25235423831198937 / 100000000000000000), (63088564756374887 / 250000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-591 / 500))) (.rat 2))))))) (.add (.rat (591 / 500)) (.div (.add .variable (.rat (-591 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (144117077247 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (589646971111 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(201889223029237019 / 1000000000000000000), (201889249235399749 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-591 / 500))) (.rat 2))))))) (.add (.rat (591 / 500)) (.div (.add .variable (.rat (-591 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi))
]

def farValueCertificates : List Certificate := [
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (152907971217 / 62500000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-119016 / 15625))) (.mul (.rat (294 / 125)) (.add .variable (.rat (-1))))))) (.asin (20935413333 / 40000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (25263251653 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (295151689251 / 200000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-119016 / 15625))) (.mul (.rat (294 / 125)) (.add .variable (.rat (-1))))))) (.asin (88853283117 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (90963414687 / 500000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (104048177659 / 50000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-119016 / 15625))) (.mul (.rat (294 / 125)) (.add .variable (.rat (-1))))))) (.asin (92343371097 / 200000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (43372261983 / 200000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1907981356577 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-119016 / 15625))) (.mul (.rat (294 / 125)) (.add .variable (.rat (-1))))))) (.asin (107533462757 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi))
]

def nearCeiling : ℚ := (150957683681 / 1000000000000)
def farCeiling : ℚ := (34196035143 / 62500000000)

attribute [irreducible] nearValueCertificates farValueCertificates

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case23
