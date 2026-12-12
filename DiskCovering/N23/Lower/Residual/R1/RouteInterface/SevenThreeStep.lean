module

public import DiskCovering.N23.Lower.Residual.R1.FiniteRoutes
public import DiskCovering.N23.Lower.Certificates.Catalog.SevenThreeStep

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.R1.RouteInterface.SevenThreeStepCatalogue
open DiskCovering.N23.Lower.Residual.R1.FiniteRoutes

theorem sources_length : Certificates.Catalog.AreaCertificate.SevenThreeStep.sources.length = 58 := by
  decide +kernel

def accept (r : Route 58) : Bool :=
  FiniteRoutes.Route.check Certificates.Catalog.AreaCertificate.SevenThreeStep.sources sources_length r

end DiskCovering.N23.Lower.Residual.R1.RouteInterface.SevenThreeStepCatalogue
