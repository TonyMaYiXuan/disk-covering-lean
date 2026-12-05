module

public import DiskCovering.N23.Lower.R1.RouteData.SevenThreeStepBlock001
public import DiskCovering.N23.Lower.R1.RouteInterface.SevenThreeStep
meta import DiskCovering.N23.Lower.R1.RouteData.SevenThreeStepBlock001
meta import DiskCovering.N23.Lower.R1.RouteInterface.SevenThreeStep

@[expose] public section

namespace DiskCovering.N23.R1.SevenThreeStepBlock001

theorem checked : rows.all SevenThreeStepCatalogue.accept = true := by
  native_decide

def checkedRows : {rs : List (FiniteRoutes.Route 58) //
    rs.all SevenThreeStepCatalogue.accept = true} := ⟨rows, checked⟩

attribute [irreducible] checkedRows

end DiskCovering.N23.R1.SevenThreeStepBlock001
