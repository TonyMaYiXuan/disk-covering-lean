module

public import DiskCovering.N23.Lower.Residual.R1.FiniteRoutes
public import DiskCovering.N23.Lower.Certificates.LocalCatalog.RepeatedRim

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.R1.RouteInterface.RepeatedRimCatalogue
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N23.Lower.Residual.R1.FiniteRoutes

theorem sources_length : Certificates.LocalCatalog.AreaCertificate.Catalog.RepeatedRim.sources.length = 916 := by
  decide +kernel

def accept (r : Route 916) : Bool :=
  FiniteRoutes.Route.check Certificates.LocalCatalog.AreaCertificate.Catalog.RepeatedRim.sources sources_length r

end DiskCovering.N23.Lower.Residual.R1.RouteInterface.RepeatedRimCatalogue
