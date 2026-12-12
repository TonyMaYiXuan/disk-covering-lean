module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Data.Case10
public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

@[expose] public section

/-! Generated exact value certificates on the unchanged endpoint and
retained-root intervals. No interval is subdivided by this generator. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case10
open DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

def nearValueCertificates : List Certificate := [
  (.div (.add (.mul (.rat (123 / 50)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (705433622809 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(167286476829509517 / 500000000000000000), (66914590731803807 / 200000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-279 / 250))) (.rat 2))))))) (.add (.rat (279 / 250)) (.div (.add .variable (.rat (-279 / 250))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (132102950239 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (492227133079 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨0, (1 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-279 / 250))) (.rat 2))))))) (.add (.rat (279 / 250)) (.div (.add .variable (.rat (-279 / 250))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (110002223553 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (605482728101 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(38715030649850501 / 200000000000000000), (193575170658782193 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-279 / 250))) (.rat 2))))))) (.add (.rat (279 / 250)) (.div (.add .variable (.rat (-279 / 250))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (117667856269 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (584235053949 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(79999220525961699 / 500000000000000000), (39999615561113321 / 250000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-279 / 250))) (.rat 2))))))) (.add (.rat (279 / 250)) (.div (.add .variable (.rat (-279 / 250))) (.rat 2)))))) (.mul (.rat 2) .pi))
]

def farValueCertificates : List Certificate := [
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (2582329150669 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-77679 / 10000))) (.mul (.rat (111 / 50)) (.add .variable (.rat (-1))))))) (.asin (20935413333 / 40000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (25263251653 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1493832408311 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-77679 / 10000))) (.mul (.rat (111 / 50)) (.add .variable (.rat (-1))))))) (.asin (88853283117 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (169055450519 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (2207549244263 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-77679 / 10000))) (.mul (.rat (111 / 50)) (.add .variable (.rat (-1))))))) (.asin (58861760157 / 125000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (208141845091 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1006799434519 / 500000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-77679 / 10000))) (.mul (.rat (111 / 50)) (.add .variable (.rat (-1))))))) (.asin (87838800113 / 200000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi))
]

def nearCeiling : ℚ := (139433767303 / 1000000000000)
def farCeiling : ℚ := (558665067233 / 1000000000000)

attribute [irreducible] nearValueCertificates farValueCertificates

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case10
