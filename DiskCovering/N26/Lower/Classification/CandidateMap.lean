module

public import DiskCovering.N26.Lower.Candidate.Incidence
public import DiskCovering.Geometry.Radial.RadialStrictVoronoiCover
public import DiskCovering.N26.Lower.Geometry.RadialBoundarySwitches

@[expose] public section

namespace DiskCovering.N26.Lower.Classification
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq length_vsub_swap sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)

noncomputable section
open DiskCovering.N26.Lower.Candidate

/-- The physical transport is a single map of the original sites. All three
    rods in a contact row use the witness of the same actual Voronoi face. -/
structure CandidateMap {R : ℝ} (D : RadialStrictVoronoiCover 26 R) where
  pin : Anchor ≃ Fin D.B
  cyclic :
    (∀ i, pin (finRotate 16 i) = D.boundary.next (pin i)) ∨
    (∀ i, D.boundary.next (pin (finRotate 16 i)) = pin i)
  site : Center → Fin D.m
  face : Interior → D.Face
  boundaryContact : ∀ j k, VoronoiCell D.center (site (ownersOfPair j k))
    (D.boundary.switch (pin (anchorOfPair j)))
  faceContact : ∀ j k, site (ownersOfTriple j k) ∈ (face j).val

namespace CandidateMap

variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (T : CandidateMap D)

def pinPoint (i : Anchor) : Point := D.boundary.switch (T.pin i)

def point : Node → Point :=
  positions T.pinPoint (fun i => D.center (T.site i)) (fun j => D.witness (T.face j))

theorem pin_unit (i : Anchor) : sqNorm (T.pinPoint i) = 1 :=
  D.boundary.switch_unit _

theorem rod_le (e : Rod) :
    length (vsub (T.point (edge e).1) (T.point (edge e).2)) ≤ D.rho := by
  refine mapped_rods T.pinPoint (fun i => D.center (T.site i)) (fun j => D.witness (T.face j))
    id D.rho ?_ ?_ e
  · intro j k
    have hs := cell_distance_le D.covering (T.boundaryContact j k)
    let a := T.pinPoint (anchorOfPair j)
    let c := D.center (T.site (ownersOfPair j k))
    have hs' : sqDist a c ≤ D.rho^2 := hs
    have hsq : length (vsub a c)^2 = sqDist a c := by rw [length_sq]; rfl
    change length (vsub c a) ≤ D.rho
    rw [length_vsub_swap c a]
    nlinarith [length_nonneg (vsub a c), D.radius_nonneg]
  · intro j k
    rw [length_vsub_swap]
    exact D.witness_rod_length _ (T.faceContact j k)

end CandidateMap
end
end DiskCovering.N26.Lower.Classification
