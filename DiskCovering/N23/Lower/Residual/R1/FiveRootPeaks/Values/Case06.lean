module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Data.Case06
public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

@[expose] public section

/-! Generated exact value certificates on the unchanged endpoint and
retained-root intervals. No interval is subdivided by this generator. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case06
open DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

def nearValueCertificates : List Certificate := [
  (.div (.add (.mul (.rat (123 / 50)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (27467148947 / 40000000000) (.div (.add (.rat 1) (.sqrt ⟨(74256129801919143 / 250000000000000000), (297024519207676573 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1091 / 1000))) (.rat 2))))))) (.add (.rat (1091 / 1000)) (.div (.add .variable (.rat (-1091 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (118132221339 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (99729934161 / 200000000000) (.div (.add (.rat 1) (.sqrt ⟨0, (1 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1091 / 1000))) (.rat 2))))))) (.add (.rat (1091 / 1000)) (.div (.add .variable (.rat (-1091 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (49426524211 / 500000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (298754765169 / 500000000000) (.div (.add (.rat 1) (.sqrt ⟨(84168669737710197 / 500000000000000000), (3366747104539997 / 20000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1091 / 1000))) (.rat 2))))))) (.add (.rat (1091 / 1000)) (.div (.add .variable (.rat (-1091 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (104984388263 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (580711429339 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(141631669097891091 / 1000000000000000000), (141631687899122829 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1091 / 1000))) (.rat 2))))))) (.add (.rat (1091 / 1000)) (.div (.add .variable (.rat (-1091 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi))
]

def farValueCertificates : List Certificate := [
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1325912070193 / 500000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7827111 / 1000000))) (.mul (.rat (1083 / 500)) (.add .variable (.rat (-1))))))) (.asin (20935413333 / 40000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (25263251653 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (750724219099 / 500000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7827111 / 1000000))) (.mul (.rat (1083 / 500)) (.add .variable (.rat (-1))))))) (.asin (88853283117 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (80868219857 / 500000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (2273959421979 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7827111 / 1000000))) (.mul (.rat (1083 / 500)) (.add .variable (.rat (-1))))))) (.asin (237836208217 / 500000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (40656586007 / 200000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (413515622161 / 200000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7827111 / 1000000))) (.mul (.rat (1083 / 500)) (.add .variable (.rat (-1))))))) (.asin (443843554013 / 1000000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi))
]

def nearCeiling : ℚ := (133799655487 / 1000000000000)
def farCeiling : ℚ := (564263975751 / 1000000000000)

attribute [irreducible] nearValueCertificates farValueCertificates

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case06
