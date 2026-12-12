module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Data.Case26
public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

@[expose] public section

/-! Generated exact value certificates on the unchanged endpoint and
retained-root intervals. No interval is subdivided by this generator. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case26
open DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

def nearValueCertificates : List Certificate := [
  (.div (.add (.mul (.rat (123 / 50)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (753135186879 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(87437719234901437 / 200000000000000000), (218594298087253593 / 500000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-601 / 500))) (.rat 2))))))) (.add (.rat (601 / 500)) (.div (.add .variable (.rat (-601 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (42076064581 / 250000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (471398394917 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨0, (1 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-601 / 500))) (.rat 2))))))) (.add (.rat (601 / 500)) (.div (.add .variable (.rat (-601 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (138343412807 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (626004826179 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(671600300004401 / 2500000000000000), (33580017688547227 / 125000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-601 / 500))) (.rat 2))))))) (.add (.rat (601 / 500)) (.div (.add .variable (.rat (-601 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (150717292969 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (295319225881 / 500000000000) (.div (.add (.rat 1) (.sqrt ⟨(21344176357697857 / 100000000000000000), (42688358206171253 / 200000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-601 / 500))) (.rat 2))))))) (.add (.rat (601 / 500)) (.div (.add .variable (.rat (-601 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi))
]

def farValueCertificates : List Certificate := [
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1206701120069 / 500000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-302879 / 40000))) (.mul (.rat (239 / 100)) (.add .variable (.rat (-1))))))) (.asin (20935413333 / 40000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (25263251653 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1470684076793 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-302879 / 40000))) (.mul (.rat (239 / 100)) (.add .variable (.rat (-1))))))) (.asin (88853283117 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (184818106427 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (205070128009 / 100000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-302879 / 40000))) (.mul (.rat (239 / 100)) (.add .variable (.rat (-1))))))) (.asin (229753126677 / 500000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (109414947333 / 500000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1882374610747 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-302879 / 40000))) (.mul (.rat (239 / 100)) (.add .variable (.rat (-1))))))) (.asin (42793873271 / 100000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi))
]

def nearCeiling : ℚ := (38449033987 / 250000000000)
def farCeiling : ℚ := (544232335971 / 1000000000000)

attribute [irreducible] nearValueCertificates farValueCertificates

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case26
