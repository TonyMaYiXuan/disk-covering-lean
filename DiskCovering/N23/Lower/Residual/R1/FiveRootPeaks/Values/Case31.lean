module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Data.Case31
public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

@[expose] public section

/-! Generated exact value certificates on the unchanged endpoint and
retained-root intervals. No interval is subdivided by this generator. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case31
open DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

def nearValueCertificates : List Certificate := [
  (.div (.add (.mul (.rat (123 / 50)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (774374187101 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(97590618565786721 / 200000000000000000), (243976546414466803 / 500000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-251 / 200))) (.rat 2))))))) (.add (.rat (251 / 200)) (.div (.add .variable (.rat (-251 / 200))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (184885181273 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (114863551293 / 250000000000) (.div (.add (.rat 1) (.sqrt ⟨0, (1 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-251 / 200))) (.rat 2))))))) (.add (.rat (251 / 200)) (.div (.add .variable (.rat (-251 / 200))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (151119444461 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (635498243461 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(309394894622442727 / 1000000000000000000), (77348729478059999 / 250000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-251 / 200))) (.rat 2))))))) (.add (.rat (251 / 200)) (.div (.add .variable (.rat (-251 / 200))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (165941551233 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (148123468149 / 250000000000) (.div (.add (.rat 1) (.sqrt ⟨(242583112357703959 / 1000000000000000000), (242583142661586797 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-251 / 200))) (.rat 2))))))) (.add (.rat (251 / 200)) (.div (.add .variable (.rat (-251 / 200))) (.rat 2)))))) (.mul (.rat 2) .pi))
]

def farValueCertificates : List Certificate := [
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (2340814907939 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7459919 / 1000000))) (.mul (.rat (1241 / 500)) (.add .variable (.rat (-1))))))) (.asin (20935413333 / 40000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (25263251653 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1458610389933 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7459919 / 1000000))) (.mul (.rat (1241 / 500)) (.add .variable (.rat (-1))))))) (.asin (88853283117 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (5964219409 / 31250000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1985207685441 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7459919 / 1000000))) (.mul (.rat (1241 / 500)) (.add .variable (.rat (-1))))))) (.asin (454694866591 / 1000000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (5573227221 / 25000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (365330120587 / 200000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7459919 / 1000000))) (.mul (.rat (1241 / 500)) (.add .variable (.rat (-1))))))) (.asin (211578199139 / 500000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi))
]

def nearCeiling : ℚ := (20038643371 / 125000000000)
def farCeiling : ℚ := (268885055159 / 500000000000)

attribute [irreducible] nearValueCertificates farValueCertificates

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case31
