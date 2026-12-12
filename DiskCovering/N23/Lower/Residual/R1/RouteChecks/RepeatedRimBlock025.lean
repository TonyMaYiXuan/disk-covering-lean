module

public import DiskCovering.N23.Lower.Residual.R1.RouteData.RepeatedRimBlock025
public import DiskCovering.N23.Lower.Residual.R1.RouteInterface.RepeatedRim
meta import DiskCovering.N23.Lower.Residual.R1.RouteData.RepeatedRimBlock025
meta import DiskCovering.N23.Lower.Residual.R1.RouteInterface.RepeatedRim

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.R1.RouteChecks.RepeatedRimBlock025
open RouteData.RepeatedRimBlock025 (rows)

theorem checked : rows.all RouteInterface.RepeatedRimCatalogue.accept = true := by
  native_decide

def checkedRows : {rs : List (DiskCovering.N23.Lower.Residual.R1.FiniteRoutes.Route 916) //
    rs.all RouteInterface.RepeatedRimCatalogue.accept = true} := ⟨rows, checked⟩

attribute [irreducible] checkedRows

end DiskCovering.N23.Lower.Residual.R1.RouteChecks.RepeatedRimBlock025
