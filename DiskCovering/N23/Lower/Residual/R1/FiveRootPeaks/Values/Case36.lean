module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Data.Case36
public import DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

@[expose] public section

/-! Generated exact value certificates on the unchanged endpoint and
retained-root intervals. No interval is subdivided by this generator. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case36
open DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource

def nearValueCertificates : List Certificate := [
  (.div (.add (.mul (.rat (123 / 50)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (816191920701 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨(9491162336942951 / 15625000000000000), (121486877912869773 / 200000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-353 / 250))) (.rat 2))))))) (.add (.rat (353 / 250)) (.div (.add .variable (.rat (-353 / 250))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (219219954203 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (427496275273 / 1000000000000) (.div (.add (.rat 1) (.sqrt ⟨0, (1 / 1000000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-353 / 250))) (.rat 2))))))) (.add (.rat (353 / 250)) (.div (.add .variable (.rat (-353 / 250))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (22224849597 / 125000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (163951481689 / 250000000000) (.div (.add (.rat 1) (.sqrt ⟨(20782948802187283 / 50000000000000000), (103914750715680901 / 250000000000000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-353 / 250))) (.rat 2))))))) (.add (.rat (353 / 250)) (.div (.add .variable (.rat (-353 / 250))) (.rat 2)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.mul (.rat (123 / 50)) (.acos (197813914431 / 1000000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.asin (11910985603 / 20000000000) (.div (.add (.rat 1) (.sqrt ⟨(322979709962472427 / 1000000000000000000), (315409908082919 / 976562500000000)⟩ (.add (.rat 1) (.neg (.sq (.div (.add .variable (.rat (-353 / 250))) (.rat 2))))))) (.add (.rat (353 / 250)) (.div (.add .variable (.rat (-353 / 250))) (.rat 2)))))) (.mul (.rat 2) .pi))
]

def farValueCertificates : List Certificate := [
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos 0 (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (2190924477771 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7158551 / 1000000))) (.mul (.rat (1357 / 500)) (.add .variable (.rat (-1))))))) (.asin (20935413333 / 40000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (25263251653 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (5583217297 / 3906250000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7158551 / 1000000))) (.mul (.rat (1357 / 500)) (.add .variable (.rat (-1))))))) (.asin (88853283117 / 250000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (20215866753 / 100000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (463370479469 / 250000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7158551 / 1000000))) (.mul (.rat (1357 / 500)) (.add .variable (.rat (-1))))))) (.asin (444883919437 / 1000000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi)),
  (.div (.add (.add (.mul (.rat (123 / 25)) (.acos (115240701861 / 500000000000) (.div (.add (.add (.sq (.rat (1000000000 / 249953777))) (.sq .variable)) (.rat (-1))) (.mul (.mul (.rat 2) (.rat (1000000000 / 249953777))) .variable)))) (.acos (1713803488447 / 1000000000000) (.div (.add (.sq (.add .variable (.rat (-1)))) (.rat (-7158551 / 1000000))) (.mul (.rat (1357 / 500)) (.add .variable (.rat (-1))))))) (.asin (206711977589 / 500000000000) (.div (.rat 1) (.add .variable (.rat (-1)))))) (.mul (.rat 2) .pi))
]

def nearCeiling : ℚ := (86993373057 / 500000000000)
def farCeiling : ℚ := (131023769019 / 250000000000)

attribute [irreducible] nearValueCertificates farValueCertificates

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case36
