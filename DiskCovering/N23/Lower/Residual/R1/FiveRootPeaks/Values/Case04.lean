module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Data.Case04
public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

@[expose] public section

/-! Generated exact value certificates on the unchanged endpoint and
retained-root intervals. No interval is subdivided by this generator. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case04
open DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

def nearValueCertificates : List Certificate := [
  (.div (.add (.mul (.rat (123 / 50)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (83984856627 / 125000000000) (.div (.add (.rat 1) (.sqrt ⟨(3352203741571653 / 12500000000000000), (268176299325732241 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-537 / 500))) (.rat 2))))))) (.add (.rat (537 / 500)) (.div (.add .variable (.rat (-537 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (26796106549 / 250000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (62889831473 / 125000000000) (.div (.add (.rat 1) (.sqrt ⟨0, (1 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-537 / 500))) (.rat 2))))))) (.add (.rat (537 / 500)) (.div (.add .variable (.rat (-537 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (90029858433 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (591199890793 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(149680788518990873 / 1000000000000000000), (149680802941217709 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-537 / 500))) (.rat 2))))))) (.add (.rat (537 / 500)) (.div (.add .variable (.rat (-537 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (95076525911 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (577499879087 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(127785195862445259 / 1000000000000000000), (31946303202071517 / 250000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-537 / 500))) (.rat 2))))))) (.add (.rat (537 / 500)) (.div (.add .variable (.rat (-537 / 500))) (.rat 2)))))) (.mul (.rat 2) .pi))
]

def farValueCertificates : List Certificate := [
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (2708759264211 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-122936 / 15625))) (.mul (.rat (266 / 125)) (.add .variable (.rat (-1))))))) (.asin (20935413333 / 40000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (25263251653 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (753446885849 / 500000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-122936 / 15625))) (.mul (.rat (266 / 125)) (.add .variable (.rat (-1))))))) (.asin (88853283117 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (1941284817 / 12500000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (72788416473 / 31250000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-122936 / 15625))) (.mul (.rat (266 / 125)) (.add .variable (.rat (-1))))))) (.asin (119908211669 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (199119749333 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1055688513529 / 500000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-122936 / 15625))) (.mul (.rat (266 / 125)) (.add .variable (.rat (-1))))))) (.asin (447634094717 / 1000000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi))
]

def nearCeiling : ℚ := (1010476403 / 7812500000)
def farCeiling : ℚ := (568652952779 / 1000000000000)

attribute [irreducible] nearValueCertificates farValueCertificates

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case04
