module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Data.Case08
public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

@[expose] public section

/-! Generated exact value certificates on the unchanged endpoint and
retained-root intervals. No interval is subdivided by this generator. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case08
open DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

def nearValueCertificates : List Certificate := [
  (.div (.add (.mul (.rat (123 / 50)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (139362988709 / 200000000000) (.div (.add (.rat 1) (.sqrt ⟨(158583277090876717 / 500000000000000000), (63433310836350687 / 200000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-138 / 125))) (.rat 2))))))) (.add (.rat (138 / 125)) (.div (.add .variable (.rat (-138 / 125))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (125668189083 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (3962304987 / 8000000000) (.div (.add (.rat 1) (.sqrt ⟨0, (1 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-138 / 125))) (.rat 2))))))) (.add (.rat (138 / 125)) (.div (.add .variable (.rat (-138 / 125))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (104882407101 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (60181927303 / 100000000000) (.div (.add (.rat 1) (.sqrt ⟨(181737067400250433 / 1000000000000000000), (3634741681029979 / 20000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-138 / 125))) (.rat 2))))))) (.add (.rat (138 / 125)) (.div (.add .variable (.rat (-138 / 125))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (111820681467 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (145672627021 / 250000000000) (.div (.add (.rat 1) (.sqrt ⟨(75713839485989639 / 500000000000000000), (15142769906017537 / 100000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-138 / 125))) (.rat 2))))))) (.add (.rat (138 / 125)) (.div (.add .variable (.rat (-138 / 125))) (.rat 2)))))) (.mul (.rat 2) .pi))
]

def farValueCertificates : List Certificate := [
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1305928371599 / 500000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-1948599 / 250000))) (.mul (.rat (549 / 250)) (.add .variable (.rat (-1))))))) (.asin (20935413333 / 40000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (25263251653 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (149720019329 / 100000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-1948599 / 250000))) (.mul (.rat (549 / 250)) (.add .variable (.rat (-1))))))) (.asin (88853283117 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (166012825191 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (2235627060923 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-1948599 / 250000))) (.mul (.rat (549 / 250)) (.add .variable (.rat (-1))))))) (.asin (236458504409 / 500000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (51527257361 / 250000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (254571774353 / 125000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-1948599 / 250000))) (.mul (.rat (549 / 250)) (.add .variable (.rat (-1))))))) (.asin (110292633 / 250000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi))
]

def nearCeiling : ℚ := (34211548461 / 250000000000)
def farCeiling : ℚ := (561073245071 / 1000000000000)

attribute [irreducible] nearValueCertificates farValueCertificates

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case08
