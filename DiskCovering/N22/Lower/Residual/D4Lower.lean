module

public import DiskCovering.N22.Lower.Residual.ActualScalarExclusion
public import DiskCovering.N22.Lower.Residual.ActualMixedOwners

@[expose] public section

namespace DiskCovering.N22.Residual.D4Lower

open Classification

/-- Complete D4 exclusion.  The full scalar census disposes of its seven
scalar roles; the surviving same, mixed and two-double roles use the actual
small-circle resource and their complete radial rectangle certificates. -/
theorem excluded (D : StrictVoronoiCover) (C : D.ActualAngularCycle)
    (hD : C.parentCase .d4) : False := by
  obtain ⟨hB,hI,hk,_,_,o,ho,l,r,hl,hr,hremaining⟩ := hD
  have hfull : C.cycle.length=D.I := by omega
  rcases hremaining with ⟨hK7,hrole⟩ | ⟨hK6,hlr,hl2,hr2⟩
  · by_cases hlr : l=r
    · have hsame := C.incident_indices_same o l r hl hr hlr
      exact C.same_radial_impossible .same (Or.inr rfl)
        (by simpa using hB) (by simpa using hK7) (by omega) hfull o ho hsame
    · rcases hrole with heq | hl2 | hr2
      · exact hlr heq
      · exact C.mixed_radial_impossible hB hk hK7 hfull o ho l r hlr
          (Or.inl ⟨hl,hr⟩) hl2
      · exact C.mixed_radial_impossible hB hk hK7 hfull o ho r l (Ne.symm hlr)
          (Or.inr ⟨hl,hr⟩) hr2
  · exact C.two_radial_impossible hB hk hK6 hfull o ho l r hlr
      (Or.inl ⟨hl,hr⟩) hl2 hr2

end DiskCovering.N22.Residual.D4Lower
