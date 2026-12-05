module

public import DiskCovering.N23.Lower.R1.FiniteRoutes
public import DiskCovering.N23.Lower.AreaCertificate.Catalog.SevenThreeStep

@[expose] public section

namespace DiskCovering.N23.R1.SevenThreeStepCatalogue
open FiniteRoutes

theorem sources_length : AreaCertificate.Catalog.SevenThreeStep.sources.length = 58 := by
  decide +kernel

def accept (r : Route 58) : Bool :=
  Route.check AreaCertificate.Catalog.SevenThreeStep.sources sources_length r

end DiskCovering.N23.R1.SevenThreeStepCatalogue
