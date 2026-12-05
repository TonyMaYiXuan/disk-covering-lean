module

public import DiskCovering.N23.Lower.R1.FiniteRoutes
public import DiskCovering.N23.Lower.AreaCertificate.LocalCatalog.TwoEarsLong

@[expose] public section

namespace DiskCovering.N23.R1.TwoEarsLongCatalogue
open FiniteRoutes

theorem sources_length : AreaCertificate.Catalog.TwoEarsLong.sources.length = 280 := by
  decide +kernel

def accept (r : Route 280) : Bool :=
  Route.check AreaCertificate.Catalog.TwoEarsLong.sources sources_length r

end DiskCovering.N23.R1.TwoEarsLongCatalogue
