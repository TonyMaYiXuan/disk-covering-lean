module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Data.Case01
public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

@[expose] public section

/-! Generated exact value certificates on the unchanged endpoint and
retained-root intervals. No interval is subdivided by this generator. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case01
open DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

def nearValueCertificates : List Certificate := [
  (.div (.add (.mul (.rat (123 / 50)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (12629763579 / 20000000000) (.div (.add (.rat 1) (.sqrt ⟨(96064057839373321 / 500000000000000000), (192128115678746643 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-519 / 500))) (.rat 2))))))) (.add (.rat (519 / 500)) (.div (.add .variable (.rat (-519 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (3103554669 / 40000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (16027084383 / 31250000000) (.div (.add (.rat 1) (.sqrt ⟨0, (1 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-519 / 500))) (.rat 2))))))) (.add (.rat (519 / 500)) (.div (.add .variable (.rat (-519 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (65806378337 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (71716706203 / 125000000000) (.div (.add (.rat 1) (.sqrt ⟨(12908346909908853 / 125000000000000000), (12908348246866579 / 125000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-519 / 500))) (.rat 2))))))) (.add (.rat (519 / 500)) (.div (.add .variable (.rat (-519 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (2737907943 / 40000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (141685779433 / 250000000000) (.div (.add (.rat 1) (.sqrt ⟨(9190396632369013 / 100000000000000000), (45951989177601333 / 500000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-519 / 500))) (.rat 2))))))) (.add (.rat (519 / 500)) (.div (.add .variable (.rat (-519 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi))
]

def farValueCertificates : List Certificate := [
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1443880382339 / 500000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7957559 / 1000000))) (.mul (.rat (1021 / 500)) (.add .variable (.rat (-1))))))) (.asin (20935413333 / 40000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (25263251653 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1519503434117 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7957559 / 1000000))) (.mul (.rat (1021 / 500)) (.add .variable (.rat (-1))))))) (.asin (88853283117 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (65978343049 / 500000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1253911773307 / 500000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7957559 / 1000000))) (.mul (.rat (1021 / 500)) (.add .variable (.rat (-1))))))) (.asin (492298765269 / 1000000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (185472319393 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (2241084114247 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7957559 / 1000000))) (.mul (.rat (1021 / 500)) (.add .variable (.rat (-1))))))) (.asin (114749468299 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi))
]

def nearCeiling : ℚ := (117077135939 / 1000000000000)
def farCeiling : ℚ := (113439837 / 195312500)

attribute [irreducible] nearValueCertificates farValueCertificates

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case01
