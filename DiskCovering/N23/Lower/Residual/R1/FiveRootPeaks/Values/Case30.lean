module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Data.Case30
public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

@[expose] public section

/-! Generated exact value certificates on the unchanged endpoint and
retained-root intervals. No interval is subdivided by this generator. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case30
open DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

def nearValueCertificates : List Certificate := [
  (.div (.add (.mul (.rat (123 / 50)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (153842761717 / 200000000000) (.div (.add (.rat 1) (.sqrt ⟨(237607366714483119 / 500000000000000000), (475214733428966239 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1241 / 1000))) (.rat 2))))))) (.add (.rat (1241 / 1000)) (.div (.add .variable (.rat (-1241 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (180820377407 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (57818438089 / 125000000000) (.div (.add (.rat 1) (.sqrt ⟨0, (1 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1241 / 1000))) (.rat 2))))))) (.add (.rat (1241 / 1000)) (.div (.add .variable (.rat (-1241 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (147993919231 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (316579083923 / 500000000000) (.div (.add (.rat 1) (.sqrt ⟨(59786065714791503 / 200000000000000000), (5978607028636421 / 20000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1241 / 1000))) (.rat 2))))))) (.add (.rat (1241 / 1000)) (.div (.add .variable (.rat (-1241 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (162203494959 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (592086513071 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(235051520788100747 / 1000000000000000000), (58762887599341841 / 250000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-1241 / 1000))) (.rat 2))))))) (.add (.rat (1241 / 1000)) (.div (.add .variable (.rat (-1241 / 1000))) (.rat 2)))))) (.mul (.rat 2) .pi))
]

def farValueCertificates : List Certificate := [
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (2358837019749 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7489559 / 1000000))) (.mul (.rat (1229 / 500)) (.add .variable (.rat (-1))))))) (.asin (20935413333 / 40000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (25263251653 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1461732502961 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7489559 / 1000000))) (.mul (.rat (1229 / 500)) (.add .variable (.rat (-1))))))) (.asin (88853283117 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (37878571429 / 200000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1000682080803 / 500000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7489559 / 1000000))) (.mul (.rat (1229 / 500)) (.add .variable (.rat (-1))))))) (.asin (227942739449 / 500000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (221938631043 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1840429833213 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7489559 / 1000000))) (.mul (.rat (1229 / 500)) (.add .variable (.rat (-1))))))) (.asin (42433995651 / 100000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi))
]

def nearCeiling : ℚ := (158713003103 / 1000000000000)
def farCeiling : ℚ := (10787720979 / 20000000000)

attribute [irreducible] nearValueCertificates farValueCertificates

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case30
