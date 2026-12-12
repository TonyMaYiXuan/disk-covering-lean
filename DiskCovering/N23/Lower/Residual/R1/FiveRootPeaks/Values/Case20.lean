module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Data.Case20
public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

@[expose] public section

/-! Generated exact value certificates on the unchanged endpoint and
retained-root intervals. No interval is subdivided by this generator. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case20
open DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

def nearValueCertificates : List Certificate := [
  (.div (.add (.mul (.rat (123 / 50)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (735617967457 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(15921434806662743 / 40000000000000000), (3109655235676317 / 7812500000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-583 / 500))) (.rat 2))))))) (.add (.rat (583 / 500)) (.div (.add .variable (.rat (-583 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (38718634029 / 250000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (479888775461 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨0, (1 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-583 / 500))) (.rat 2))))))) (.add (.rat (583 / 500)) (.div (.add .variable (.rat (-583 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (127915358521 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (9662270123 / 15625000000) (.div (.add (.rat 1) (.sqrt ⟨(238889240092517997 / 1000000000000000000), (7465289378513483 / 31250000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-583 / 500))) (.rat 2))))))) (.add (.rat (583 / 500)) (.div (.add .variable (.rat (-583 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (138427513741 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (29434288449 / 50000000000) (.div (.add (.rat 1) (.sqrt ⟨(38468676569366939 / 200000000000000000), (96171703987344463 / 500000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-583 / 500))) (.rat 2))))))) (.add (.rat (583 / 500)) (.div (.add .variable (.rat (-583 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi))
]

def farValueCertificates : List Certificate := [
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (2474268137521 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7652079 / 1000000))) (.mul (.rat (1161 / 500)) (.add .variable (.rat (-1))))))) (.asin (20935413333 / 40000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (25263251653 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1479803286483 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7652079 / 1000000))) (.mul (.rat (1161 / 500)) (.add .variable (.rat (-1))))))) (.asin (88853283117 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (179435193427 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (2106489317273 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7652079 / 1000000))) (.mul (.rat (1161 / 500)) (.add .variable (.rat (-1))))))) (.asin (463575957301 / 1000000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (21516506521 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1929492362857 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7652079 / 1000000))) (.mul (.rat (1161 / 500)) (.add .variable (.rat (-1))))))) (.asin (215988762799 / 500000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi))
]

def nearCeiling : ℚ := (148500644851 / 1000000000000)
def farCeiling : ℚ := (549543942671 / 1000000000000)

attribute [irreducible] nearValueCertificates farValueCertificates

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case20
