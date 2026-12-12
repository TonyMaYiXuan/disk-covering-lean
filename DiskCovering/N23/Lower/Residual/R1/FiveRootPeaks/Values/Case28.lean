module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Data.Case28
public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

@[expose] public section

/-! Generated exact value certificates on the unchanged endpoint and
retained-root intervals. No interval is subdivided by this generator. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case28
open DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

def nearValueCertificates : List Certificate := [
  (.div (.add (.mul (.rat (123 / 50)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (760473552769 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(90851726701377121 / 200000000000000000), (227129316753442803 / 500000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1219 / 1000))) (.rat 2))))))) (.add (.rat (1219 / 1000)) (.div (.add .variable (.rat (-1219 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (86995504331 / 500000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (93499438957 / 200000000000) (.div (.add (.rat 1) (.sqrt ⟨0, (1 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1219 / 1000))) (.rat 2))))))) (.add (.rat (1219 / 1000)) (.div (.add .variable (.rat (-1219 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (71367280143 / 500000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (629246522809 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(282063726987511121 / 1000000000000000000), (282063749112106797 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1219 / 1000))) (.rat 2))))))) (.add (.rat (1219 / 1000)) (.div (.add .variable (.rat (-1219 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (155931945831 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (295668027303 / 500000000000) (.div (.add (.rat 1) (.sqrt ⟨(44598135702528777 / 200000000000000000), (21776436225417 / 97656250000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1219 / 1000))) (.rat 2))))))) (.add (.rat (1219 / 1000)) (.div (.add .variable (.rat (-1219 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi))
]

def farValueCertificates : List Certificate := [
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (597161279681 / 250000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-75359 / 10000))) (.mul (.rat (121 / 50)) (.add .variable (.rat (-1))))))) (.asin (20935413333 / 40000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (25263251653 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1466715082863 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-75359 / 10000))) (.mul (.rat (121 / 50)) (.add .variable (.rat (-1))))))) (.asin (88853283117 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (23365236181 / 125000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (405647535719 / 200000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-75359 / 10000))) (.mul (.rat (121 / 50)) (.add .variable (.rat (-1))))))) (.asin (228930196229 / 500000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (881043797 / 4000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1863303970843 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-75359 / 10000))) (.mul (.rat (121 / 50)) (.add .variable (.rat (-1))))))) (.asin (213151572157 / 500000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi))
]

def nearCeiling : ℚ := (31206259029 / 200000000000)
def farCeiling : ℚ := (271021273497 / 500000000000)

attribute [irreducible] nearValueCertificates farValueCertificates

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case28
