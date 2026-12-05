module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Seventeen
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Distinct
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Paired

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial

open Classification Classification.B16CandidateSource Contraction Entrance

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB}

theorem impossible {g : Family} (H : Chart P g) : False := by
  cases g with
  | seventeen => exact seventeen H
  | distinct => exact distinct H
  | paired => exact paired H

end DiskCovering.N25.B16.Plane.Spatial
