module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Data.Case07
public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

@[expose] public section

/-! Generated exact value certificates on the unchanged endpoint and
retained-root intervals. No interval is subdivided by this generator. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case07
open DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

def nearValueCertificates : List Certificate := [
  (.div (.add (.mul (.rat (123 / 50)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (692248663419 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(308050976264044091 / 1000000000000000000), (77012744066011023 / 250000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-549 / 500))) (.rat 2))))))) (.add (.rat (549 / 500)) (.div (.add .variable (.rat (-549 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (122269232479 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (496833669183 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨0, (1 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-549 / 500))) (.rat 2))))))) (.add (.rat (549 / 500)) (.div (.add .variable (.rat (-549 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (102167442083 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (119975670323 / 200000000000) (.div (.add (.rat 1) (.sqrt ⟨(35126752153069979 / 200000000000000000), (87816888506186421 / 500000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-549 / 500))) (.rat 2))))))) (.add (.rat (549 / 500)) (.div (.add .variable (.rat (-549 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (54367863107 / 500000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (290910443593 / 500000000000) (.div (.add (.rat 1) (.sqrt ⟨(73489721464715811 / 500000000000000000), (5879178497450343 / 40000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-549 / 500))) (.rat 2))))))) (.add (.rat (549 / 500)) (.div (.add .variable (.rat (-549 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi))
]

def farValueCertificates : List Certificate := [
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (2630043536511 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7809719 / 1000000))) (.mul (.rat (1091 / 500)) (.add .variable (.rat (-1))))))) (.asin (20935413333 / 40000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (25263251653 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1499177284751 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7809719 / 1000000))) (.mul (.rat (1091 / 500)) (.add .variable (.rat (-1))))))) (.asin (88853283117 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (5127817191 / 31250000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (563255688763 / 250000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7809719 / 1000000))) (.mul (.rat (1091 / 500)) (.add .variable (.rat (-1))))))) (.asin (474168332253 / 1000000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (10241672629 / 50000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (2050700018669 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7809719 / 1000000))) (.mul (.rat (1091 / 500)) (.add .variable (.rat (-1))))))) (.asin (442387487941 / 1000000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi))
]

def nearCeiling : ℚ := (135474320353 / 1000000000000)
def farCeiling : ℚ := (70316934267 / 125000000000)

attribute [irreducible] nearValueCertificates farValueCertificates

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case07
