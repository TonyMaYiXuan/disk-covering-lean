module

public import DiskCovering.N23.Lower.R1.RouteData.SixRootShortBlock000
public import DiskCovering.N23.Lower.R1.RouteInterface.SixRootShort
meta import DiskCovering.N23.Lower.R1.RouteData.SixRootShortBlock000
meta import DiskCovering.N23.Lower.R1.RouteInterface.SixRootShort

@[expose] public section

namespace DiskCovering.N23.R1.SixRootShortBlock000

theorem checked : rows.all SixRootShortCatalogue.accept = true := by
  native_decide

def checkedRows : {rs : List (FiniteRoutes.Route 37) //
    rs.all SixRootShortCatalogue.accept = true} := ⟨rows, checked⟩

attribute [irreducible] checkedRows

end DiskCovering.N23.R1.SixRootShortBlock000
