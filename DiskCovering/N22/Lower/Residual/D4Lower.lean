module

public import DiskCovering.N22.Lower.Residual.ActualScalarExclusion
public import DiskCovering.N22.Lower.Residual.ActualMixedOwners

@[expose] public section

namespace DiskCovering.N22.Lower.Residual.D4Lower
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N22.Lower.Residual.Classification DiskCovering.N22.Lower.Classification

/-- Complete D4 exclusion.  The full scalar census disposes of its seven
scalar roles; the surviving same, mixed and two-double roles use the actual
small-circle resource and their complete radial rectangle certificates. -/
theorem excluded (D : StrictVoronoiCover) (C : D.ActualAngularCycle)
    (hD : (DiskCovering.N22.Lower.Residual.Classification.StrictVoronoiCover.ActualAngularCycle.parentCase C) .d4) : False := by
  obtain ⟨hB,hI,hk,_,_,o,ho,l,r,hl,hr,hremaining⟩ := hD
  have hfull : C.cycle.length=D.I := by omega
  rcases hremaining with ⟨hK7,hrole⟩ | ⟨hK6,hlr,hl2,hr2⟩
  · by_cases hlr : l=r
    · have hsame := (DiskCovering.N22.Lower.Residual.Classification.StrictVoronoiCover.ActualAngularCycle.incident_indices_same C) o l r hl hr hlr
      exact (DiskCovering.N22.Lower.Residual.Classification.StrictVoronoiCover.ActualAngularCycle.same_radial_impossible C) .same (Or.inr rfl)
        (by simpa using hB) (by simpa using hK7) (by omega) hfull o ho hsame
    · rcases hrole with heq | hl2 | hr2
      · exact hlr heq
      · exact (DiskCovering.N22.Lower.Residual.Classification.StrictVoronoiCover.ActualAngularCycle.mixed_radial_impossible C) hB hk hK7 hfull o ho l r hlr
          (Or.inl ⟨hl,hr⟩) hl2
      · exact (DiskCovering.N22.Lower.Residual.Classification.StrictVoronoiCover.ActualAngularCycle.mixed_radial_impossible C) hB hk hK7 hfull o ho r l (Ne.symm hlr)
          (Or.inr ⟨hl,hr⟩) hr2
  · exact (DiskCovering.N22.Lower.Residual.Classification.StrictVoronoiCover.ActualAngularCycle.two_radial_impossible C) hB hk hK6 hfull o ho l r hlr
      (Or.inl ⟨hl,hr⟩) hl2 hr2

end DiskCovering.N22.Lower.Residual.D4Lower
