module

public import DiskCovering.N23.Lower.Residual.R1.FiniteRoutes
public import DiskCovering.N23.Lower.Certificates.Catalog.SixRootShort

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.R1.RouteInterface.SixRootShortCatalogue
open DiskCovering.N23.Lower.Residual.R1.FiniteRoutes

theorem sources_length : Certificates.Catalog.AreaCertificate.SixRootShort.sources.length = 37 := by
  decide +kernel

def accept (r : Route 37) : Bool :=
  FiniteRoutes.Route.check Certificates.Catalog.AreaCertificate.SixRootShort.sources sources_length r

end DiskCovering.N23.Lower.Residual.R1.RouteInterface.SixRootShortCatalogue
