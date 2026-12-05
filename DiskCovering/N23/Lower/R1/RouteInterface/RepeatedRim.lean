module

public import DiskCovering.N23.Lower.R1.FiniteRoutes
public import DiskCovering.N23.Lower.AreaCertificate.LocalCatalog.RepeatedRim

@[expose] public section

namespace DiskCovering.N23.R1.RepeatedRimCatalogue
open FiniteRoutes

theorem sources_length : AreaCertificate.Catalog.RepeatedRim.sources.length = 916 := by
  decide +kernel

def accept (r : Route 916) : Bool :=
  Route.check AreaCertificate.Catalog.RepeatedRim.sources sources_length r

end DiskCovering.N23.R1.RepeatedRimCatalogue
