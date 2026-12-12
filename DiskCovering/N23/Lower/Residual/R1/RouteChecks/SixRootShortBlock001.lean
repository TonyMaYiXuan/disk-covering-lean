module

public import DiskCovering.N23.Lower.Residual.R1.RouteData.SixRootShortBlock001
public import DiskCovering.N23.Lower.Residual.R1.RouteInterface.SixRootShort
meta import DiskCovering.N23.Lower.Residual.R1.RouteData.SixRootShortBlock001
meta import DiskCovering.N23.Lower.Residual.R1.RouteInterface.SixRootShort

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.R1.RouteChecks.SixRootShortBlock001
open RouteData.SixRootShortBlock001 (rows)

theorem checked : rows.all RouteInterface.SixRootShortCatalogue.accept = true := by
  native_decide

def checkedRows : {rs : List (DiskCovering.N23.Lower.Residual.R1.FiniteRoutes.Route 37) //
    rs.all RouteInterface.SixRootShortCatalogue.accept = true} := ⟨rows, checked⟩

attribute [irreducible] checkedRows

end DiskCovering.N23.Lower.Residual.R1.RouteChecks.SixRootShortBlock001
