module

public import DiskCovering.N23.Lower.Residual.R1.FiniteRoutes
public import DiskCovering.N23.Lower.Certificates.LocalCatalog.TwoEarsLong

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.R1.RouteInterface.TwoEarsLongCatalogue
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N23.Lower.Residual.R1.FiniteRoutes

theorem sources_length : Certificates.LocalCatalog.AreaCertificate.Catalog.TwoEarsLong.sources.length = 280 := by
  decide +kernel

def accept (r : Route 280) : Bool :=
  FiniteRoutes.Route.check Certificates.LocalCatalog.AreaCertificate.Catalog.TwoEarsLong.sources sources_length r

end DiskCovering.N23.Lower.Residual.R1.RouteInterface.TwoEarsLongCatalogue
