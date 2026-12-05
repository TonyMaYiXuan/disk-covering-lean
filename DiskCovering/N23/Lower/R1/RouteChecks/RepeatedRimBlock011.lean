module

public import DiskCovering.N23.Lower.R1.RouteData.RepeatedRimBlock011
public import DiskCovering.N23.Lower.R1.RouteInterface.RepeatedRim
meta import DiskCovering.N23.Lower.R1.RouteData.RepeatedRimBlock011
meta import DiskCovering.N23.Lower.R1.RouteInterface.RepeatedRim

@[expose] public section

namespace DiskCovering.N23.R1.RepeatedRimBlock011

theorem checked : rows.all RepeatedRimCatalogue.accept = true := by
  native_decide

def checkedRows : {rs : List (FiniteRoutes.Route 916) //
    rs.all RepeatedRimCatalogue.accept = true} := ⟨rows, checked⟩

attribute [irreducible] checkedRows

end DiskCovering.N23.R1.RepeatedRimBlock011
