module

public import DiskCovering.N23.Lower.R1.FiniteRoutes
public import DiskCovering.N23.Lower.AreaCertificate.Catalog.SixRootShort

@[expose] public section

namespace DiskCovering.N23.R1.SixRootShortCatalogue
open FiniteRoutes

theorem sources_length : AreaCertificate.Catalog.SixRootShort.sources.length = 37 := by
  decide +kernel

def accept (r : Route 37) : Bool :=
  Route.check AreaCertificate.Catalog.SixRootShort.sources sources_length r

end DiskCovering.N23.R1.SixRootShortCatalogue
