module

public import DiskCovering.N23.Lower.Residual.R1.RouteData.SevenThreeStepBlock002
public import DiskCovering.N23.Lower.Residual.R1.RouteInterface.SevenThreeStep
meta import DiskCovering.N23.Lower.Residual.R1.RouteData.SevenThreeStepBlock002
meta import DiskCovering.N23.Lower.Residual.R1.RouteInterface.SevenThreeStep

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.R1.RouteChecks.SevenThreeStepBlock002
open RouteData.SevenThreeStepBlock002 (rows)

theorem checked : rows.all RouteInterface.SevenThreeStepCatalogue.accept = true := by
  native_decide

def checkedRows : {rs : List (DiskCovering.N23.Lower.Residual.R1.FiniteRoutes.Route 58) //
    rs.all RouteInterface.SevenThreeStepCatalogue.accept = true} := ⟨rows, checked⟩

attribute [irreducible] checkedRows

end DiskCovering.N23.Lower.Residual.R1.RouteChecks.SevenThreeStepBlock002
