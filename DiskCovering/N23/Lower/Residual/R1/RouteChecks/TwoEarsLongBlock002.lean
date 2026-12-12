module

public import DiskCovering.N23.Lower.Residual.R1.RouteData.TwoEarsLongBlock002
public import DiskCovering.N23.Lower.Residual.R1.RouteInterface.TwoEarsLong
meta import DiskCovering.N23.Lower.Residual.R1.RouteData.TwoEarsLongBlock002
meta import DiskCovering.N23.Lower.Residual.R1.RouteInterface.TwoEarsLong

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.R1.RouteChecks.TwoEarsLongBlock002
open RouteData.TwoEarsLongBlock002 (rows)

theorem checked : rows.all RouteInterface.TwoEarsLongCatalogue.accept = true := by
  native_decide

def checkedRows : {rs : List (DiskCovering.N23.Lower.Residual.R1.FiniteRoutes.Route 280) //
    rs.all RouteInterface.TwoEarsLongCatalogue.accept = true} := ⟨rows, checked⟩

attribute [irreducible] checkedRows

end DiskCovering.N23.Lower.Residual.R1.RouteChecks.TwoEarsLongBlock002
