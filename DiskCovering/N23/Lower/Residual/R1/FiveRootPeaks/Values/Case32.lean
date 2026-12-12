module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Data.Case32
public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

@[expose] public section

/-! Generated exact value certificates on the unchanged endpoint and
retained-root intervals. No interval is subdivided by this generator. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case32
open DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

def nearValueCertificates : List Certificate := [
  (.div (.add (.mul (.rat (123 / 50)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (780257904777 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(62857074767362677 / 125000000000000000), (502856598138901417 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-159 / 125))) (.rat 2))))))) (.add (.rat (159 / 125)) (.div (.add .variable (.rat (-159 / 125))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (189553366183 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (227877761439 / 500000000000) (.div (.add (.rat 1) (.sqrt ⟨0, (1 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-159 / 125))) (.rat 2))))))) (.add (.rat (159 / 125)) (.div (.add .variable (.rat (-159 / 125))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (154707267419 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (638198604207 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(16092233285804241 / 50000000000000000), (321844689497889483 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-159 / 125))) (.rat 2))))))) (.add (.rat (159 / 125)) (.div (.add .variable (.rat (-159 / 125))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (170240038623 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (592931596597 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(12580245786642333 / 50000000000000000), (3145061835371103 / 12500000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-159 / 125))) (.rat 2))))))) (.add (.rat (159 / 125)) (.div (.add .variable (.rat (-159 / 125))) (.rat 2)))))) (.mul (.rat 2) .pi))
]

def farValueCertificates : List Certificate := [
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1160251696673 / 500000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-296999 / 40000))) (.mul (.rat (251 / 100)) (.add .variable (.rat (-1))))))) (.asin (20935413333 / 40000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (25263251653 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1454991235989 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-296999 / 40000))) (.mul (.rat (251 / 100)) (.add .variable (.rat (-1))))))) (.asin (88853283117 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (192475083421 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1967080954611 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-296999 / 40000))) (.mul (.rat (251 / 100)) (.add .variable (.rat (-1))))))) (.asin (453355971749 / 1000000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (44804787969 / 200000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (905584961997 / 500000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-296999 / 40000))) (.mul (.rat (251 / 100)) (.add .variable (.rat (-1))))))) (.asin (421825675453 / 1000000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi))
]

def nearCeiling : ℚ := (20267953917 / 125000000000)
def farCeiling : ℚ := (535940637139 / 1000000000000)

attribute [irreducible] nearValueCertificates farValueCertificates

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case32
