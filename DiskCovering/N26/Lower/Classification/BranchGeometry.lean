module

public import DiskCovering.N26.Lower.Classification.AnchorFunctional
public import DiskCovering.Geometry.Radial.BoundaryFaceCount

@[expose] public section

namespace DiskCovering.N26.Lower.Classification
open DiskCovering.N26.Lower.Exact (workingUpper)
open Geometry.Radial (RadialStrictVoronoiCover)

open Geometry.UnitDiskVoronoi
noncomputable section

/-- These counts concern distinct original faces and physical interior labels.
They are the budgets for the sparse witnesses, including the eight- and
nine-shell subcases and every choice of ear placement. -/
theorem exact_budgets {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (hm : D.m = 26) :
    (D.B = 14 → D.interiorSites.card = 12 ∧ (voronoiFaces D.center).card = 36) ∧
    (D.B = 15 → D.interiorSites.card = 11 ∧ (voronoiFaces D.center).card = 35) ∧
    (D.B = 16 → D.interiorSites.card = 10 ∧ (voronoiFaces D.center).card = 34) ∧
    (D.B = 17 → D.interiorSites.card = 9 ∧ (voronoiFaces D.center).card = 33) := by
  have sites := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  have faces : (voronoiFaces D.center).card + D.B + 2 = 2*D.m :=
    Geometry.Radial.BoundaryFaceOrientation.face_count D.boundary D.normalizedCover D.rho_half
  omega

/-- A checked upper price on the B14 pin functional contradicts the
physical Jensen lower bound even when vertices of the rest of the network coincide. -/
theorem fourteen_price_excludes {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (hR : R ≤ workingUpper) (hb : D.B = 14) {u : ℝ} (price : pinObjective D ≤ u)
    (gap : u < 7*(Real.sin (2*Real.pi/14)+1-Real.cos (2*Real.pi/14))) : False :=
  (not_lt_of_ge (fourteen_pin_lower D hR hb)) (price.trans_lt gap)

end
end DiskCovering.N26.Lower.Classification
