module

public import DiskCovering.N23.Lower.Certificates.PhysicalSource
public import DiskCovering.N23.Lower.Residual.Certificate

@[expose] public section

/-! A pointwise physical source assignment. Certificate inequalities hold
for arbitrary node assignments, so injectivity is unnecessary here. Every
center is nevertheless an original cover center, each face witness is an
original face witness, and the same physical frame acts on all of them.
ActualWheelDiagram constructs every field from its finite checked map; no
binding record is a premise of the public seven-wheel lower theorem. -/
namespace DiskCovering.N23.Lower.Candidate
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N23.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi
open scoped Classical
noncomputable section

structure PhysicalSourceBinding (D : StrictVoronoiCover) (s : DiskCovering.N23.Lower.Residual.Source) where
  boundary_eq : s.boundary = D.B
  boundary_le_centers : s.boundary ≤ s.centers
  frame : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap D.B
  centerLabel : Fin s.centers → Fin D.m
  owner_label : ∀ i : Fin s.boundary,
    centerLabel ⟨i.val, lt_of_lt_of_le i.isLt boundary_le_centers⟩ =
      D.framedOwner frame (Fin.cast boundary_eq i)
  faceLabel : Fin s.faces.length → D.Face
  face_vertices : ∀ k : Fin s.faces.length, ∀ v : ℕ,
    v ∈ [s.faces[k].1, s.faces[k].2.1, s.faces[k].2.2] →
      ∃ hv : v < s.centers, centerLabel ⟨v, hv⟩ ∈ (faceLabel k).val

namespace PhysicalSourceBinding

variable {D : StrictVoronoiCover} {s : DiskCovering.N23.Lower.Residual.Source} (P : PhysicalSourceBinding D s)

/-- The area view uses the residual source's own ordered faces. Its node
and rod definitions therefore coincide with the residual source's. -/
def areaBinding :
    Certificates.AreaCertificate.PhysicalSourceBinding D ⟨s.boundary, s.centers, s.faces⟩ where
  boundary_eq := P.boundary_eq
  boundary_le_centers := P.boundary_le_centers
  frame := P.frame
  centerLabel := P.centerLabel
  owner_label := P.owner_label
  faceLabel := P.faceLabel
  face_vertices := P.face_vertices

/-- Both certificate consumers use the same physical points and lifts. -/
def geometry : Residual.DBM.Geometry s D.rho :=
  let G := P.areaBinding.geometry
  { point := G.point
    lift := G.lift
    anchorNode := G.anchorNode
    anchor_base := G.anchor_base
    anchor_period := G.anchor_period
    period := G.period
    first_period := G.first_period
    anchors := G.anchors
    gaps := G.gaps
    rods := G.rods }

end PhysicalSourceBinding

end
end DiskCovering.N23.Lower.Candidate
