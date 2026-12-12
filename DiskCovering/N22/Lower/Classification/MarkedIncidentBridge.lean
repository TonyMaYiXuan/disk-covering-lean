module

public import DiskCovering.N22.Lower.Classification.OriginRoles

@[expose] public section

/-! The B = 13 incident-owner conclusion for the same actual coverage. -/
namespace DiskCovering.N22.Lower.Classification
open Geometry.Basic (length)
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

/-- If the origin site is an actual cycle vertex, both incident support
edges have the same boundary owner when there are thirteen owners. -/
theorem thirteen_incident_same (hB : D.B = 13) (i : Fin C.cycle.length)
    (hi : C.cycle.vertex i = D.originSite) : C.previousOwner i = C.nextOwner i := by
  apply D.thirteen_marked_owners_eq hB (C.previousOwner i) (C.nextOwner i)
  · exact D.physical_capacity_domain _
  · exact D.physical_capacity_domain _
  · simpa only [Residual.RadialCalculus.radial_at_U] using C.previousOwner_marked i hi
  · simpa only [Residual.RadialCalculus.radial_at_U] using C.nextOwner_marked i hi

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Lower.Classification
