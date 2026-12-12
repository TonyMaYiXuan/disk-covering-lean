module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Data.Case03
public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

@[expose] public section

/-! Generated exact value certificates on the unchanged endpoint and
retained-root intervals. No interval is subdivided by this generator. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case03
open DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

def nearValueCertificates : List Certificate := [
  (.div (.add (.mul (.rat (123 / 50)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (662143715131 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(249519195646782387 / 1000000000000000000), (62379798911695597 / 250000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-133 / 125))) (.rat 2))))))) (.add (.rat (133 / 125)) (.div (.add .variable (.rat (-133 / 125))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (25003899397 / 250000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (505787081501 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨0, (1 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-133 / 125))) (.rat 2))))))) (.add (.rat (133 / 125)) (.div (.add .variable (.rat (-133 / 125))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (42105734889 / 500000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (293514874387 / 500000000000) (.div (.add (.rat 1) (.sqrt ⟨(27587080386380943 / 200000000000000000), (68967707734636843 / 500000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-133 / 125))) (.rat 2))))))) (.add (.rat (133 / 125)) (.div (.add .variable (.rat (-133 / 125))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (1772093167 / 20000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (287587900931 / 500000000000) (.div (.add (.rat 1) (.sqrt ⟨(59459668103572757 / 500000000000000000), (59459675974140229 / 500000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-133 / 125))) (.rat 2))))))) (.add (.rat (133 / 125)) (.div (.add .variable (.rat (-133 / 125))) (.rat 2)))))) (.mul (.rat 2) .pi))
]

def farValueCertificates : List Certificate := [
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (549929533993 / 200000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-493331 / 62500))) (.mul (.rat (263 / 125)) (.add .variable (.rat (-1))))))) (.asin (20935413333 / 40000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (25263251653 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (151037160899 / 100000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-493331 / 62500))) (.mul (.rat (263 / 125)) (.add .variable (.rat (-1))))))) (.asin (88853283117 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (18801332517 / 125000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (592352164871 / 250000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-493331 / 62500))) (.mul (.rat (263 / 125)) (.add .variable (.rat (-1))))))) (.asin (120625554959 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (196044787471 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (2142379827377 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-493331 / 62500))) (.mul (.rat (263 / 125)) (.add .variable (.rat (-1))))))) (.asin (225164818611 / 500000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi))
]

def nearCeiling : ℚ := (126399258593 / 1000000000000)
def farCeiling : ℚ := (571673625969 / 1000000000000)

attribute [irreducible] nearValueCertificates farValueCertificates

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case03
