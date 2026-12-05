module

public import DiskCovering.N23.Lower.R1.RouteData.TwoEarsLongBlock008
public import DiskCovering.N23.Lower.R1.RouteInterface.TwoEarsLong
meta import DiskCovering.N23.Lower.R1.RouteData.TwoEarsLongBlock008
meta import DiskCovering.N23.Lower.R1.RouteInterface.TwoEarsLong

@[expose] public section

namespace DiskCovering.N23.R1.TwoEarsLongBlock008

theorem checked : rows.all TwoEarsLongCatalogue.accept = true := by
  native_decide

def checkedRows : {rs : List (FiniteRoutes.Route 280) //
    rs.all TwoEarsLongCatalogue.accept = true} := ⟨rows, checked⟩

attribute [irreducible] checkedRows

end DiskCovering.N23.R1.TwoEarsLongBlock008
