module

public import DiskCovering.Geometry.UnitDiskVoronoi.ActualLinks
public import DiskCovering.N20.Lower.Classification.SupportedCycle.ActualFaceLinks
public import DiskCovering.N20.Lower.Classification.SupportedCycle.PairIncidence
public import DiskCovering.N20.Lower.Classification.ActualEntrance
public import DiskCovering.Geometry.Radial.BoundaryFaceIncidence
public import DiskCovering.Geometry.Radial.RadialBoundaryAdjacency
public import DiskCovering.Geometry.FiniteComplex.FiniteCycleOrientation
public import DiskCovering.Geometry.UnitDiskVoronoi.Euler

@[expose] public section

/-!
Actual boundary-edge incidence, face connectivity, and site-link
connectivity.  The input is just a real normalized cover, its already
constructed boundary cycle, and r<1/2.  Boundary pair faces are constructed
at actual Voronoi triples, and all incidence and connectivity statements
refer to the complete actual face set.
-/

namespace DiskCovering.N20.Lower.Classification.SupportedCycle
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.FiniteComplex.FiniteLinkEuler
open Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
noncomputable section

structure BoundaryModel (m : ℕ) (r : ℝ) (centers : Fin m → Point) where
  normalized : NormalizedCover centers r
  cycle : BoundaryCycle centers
  radius_lt_half : r < 1/2

namespace BoundaryModel
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell)

variable {m : ℕ} {r : ℝ} {centers : Fin m → Point}
  (model : BoundaryModel m r centers)

def radialDiagram : RadialDiagram centers r :=
  ⟨model.normalized, model.radius_lt_half, model.cycle⟩

include model in
theorem centers_in_disk (i : Fin m) : inUnitDisk (centers i) :=
  model.radialDiagram.centers_in_disk i

include model in
theorem count_positive : 0 < m :=
  model.radialDiagram.count_positive

theorem count_ge_seven : 7 ≤ model.cycle.count :=
  model.cycle.seven_le_count model.normalized model.radius_lt_half

def boundaryEdges : Finset (Finset (Fin m)) := by
  classical
  exact Finset.univ.image (fun i : Fin model.cycle.count =>
    {model.cycle.owner i,model.cycle.owner (model.cycle.next i)})

theorem boundary_step_edge (i : Fin model.cycle.count) :
    (actualLinkSkeleton centers).Adj (model.cycle.owner i)
      (model.cycle.owner (model.cycle.next i)) :=
  model.radialDiagram.boundaryCycleIndex_step_edge i

theorem next_eq_finRotate (i : Fin model.cycle.count) :
    model.cycle.next i=finRotate model.cycle.count i := by
  apply Fin.ext
  simpa [Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next] using (Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i).symm

/-- An actual pair is on the outer owner cycle exactly when the two
clipped cells meet at an actual unit point. -/
theorem pair_mem_boundaryEdges_iff
    (_hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {i j : Fin m} (hij : i ≠ j) :
    ({i,j} : Finset (Fin m)) ∈ model.boundaryEdges ↔
      ∃ p, sqNorm p=1 ∧ VoronoiCell centers i p ∧ VoronoiCell centers j p :=
  model.radialDiagram.pair_mem_boundaryEdges_iff _hnoBoundary hij

include model in
/-- Existence and uniqueness are both actual geometry: the inner endpoint
of the boundary Voronoi segment is a triple, and every incident face has
that same endpoint as its canonical circumcenter witness. -/
theorem boundary_pair_faces_eq_one
    (_hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (_hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (_hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {i j : Fin m} (hij : i ≠ j) {p : Point} (hp : sqNorm p=1)
    (hi : VoronoiCell centers i p) (hj : VoronoiCell centers j p) :
    (voronoiPairFaces centers i j).card=1 :=
  Geometry.UnitDiskVoronoi.RadialBoundaryCycle.boundary_pair_faces_eq_one model.normalized model.radius_lt_half hij hp hi
    hj

end BoundaryModel

/-- The adapter retains the prepared cover's original circle and sites. -/
def _root_.DiskCovering.N20.Lower.Classification.Data.boundaryModel
    {R : ℝ} (D : Data R) (hRU : R ≤ radiusUpper) :
    BoundaryModel D.prepared.m D.workingRadius D.prepared.center :=
  ⟨D.prepared.normalizedCover,D.cycle,(D.below_ceiling.trans_le hRU).trans radiusUpper_lt_half⟩

/-- Every edge of the actual skeleton belongs to a real three-center face.
Boundary edges have one incident face and all other edges have two. -/
theorem BoundaryModel.actualLink_edge_has_face
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : BoundaryModel m r centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (i j : Fin m) (hadj : (actualLinkSkeleton centers).Adj i j) :
    ∃ f : ActualFace centers,
      i ∈ f.linkTriangle.vertices ∧ j ∈ f.linkTriangle.vertices :=
  @Geometry.UnitDiskVoronoi.RadialDiagram.actualLink_edge_has_face m r centers model.radialDiagram
    hnoThree hnoFour hnoBoundary i j hadj

/-- The generic incidence count is one precisely on the real owner boundary
and two on every other actual Voronoi edge. -/
theorem BoundaryModel.actualLink_pair_incidence
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : BoundaryModel m r centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (i j : Fin m) (hadj : (actualLinkSkeleton centers).Adj i j) :
    (Finset.univ.filter (fun f : ActualFace centers => s(i,j) ∈ f.linkTriangle.edges)).card =
      if ({i,j} : Finset (Fin m)) ∈ model.boundaryEdges then 1 else 2 :=
  @Geometry.UnitDiskVoronoi.RadialDiagram.actualLink_pair_incidence m r centers model.radialDiagram
    hnoThree hnoFour hnoBoundary i j hadj

/-- At a real boundary owner, the only boundary edges are its two adjacent
edges in the original cyclic owner order. -/
theorem BoundaryModel.actualLink_boundary_edges_at_owner
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : BoundaryModel m r centers)
    (i : Fin model.cycle.count) (e : Sym2 (Fin m)) :
    (e.toFinset ∈ model.boundaryEdges ∧ model.cycle.owner i ∈ e) ↔
      e = s(model.cycle.owner i,
        model.cycle.owner (model.cycle.next i)) ∨
      e = s(model.cycle.owner
        ((finRotate model.cycle.count).symm i), model.cycle.owner i) :=
  @Geometry.UnitDiskVoronoi.RadialDiagram.actualLink_boundary_edges_at_owner m r centers
    model.radialDiagram i e

/-- The two actual faces on the boundary edges adjacent to one boundary
owner are connected through faces at that same owner. -/
theorem BoundaryModel.actualLink_boundary_faces_reachable
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : BoundaryModel m r centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (i : Fin model.cycle.count) (f g : ActualFace centers)
    (hf : s(model.cycle.owner
      ((finRotate model.cycle.count).symm i),
      model.cycle.owner i) ∈ f.linkTriangle.edges)
    (hg : s(model.cycle.owner i,
      model.cycle.owner (model.cycle.next i)) ∈ g.linkTriangle.edges) :
    (Geometry.FiniteComplex.FiniteLinkGraph.faceGraph
      (fun f : ActualFace centers => fun e => e ∈ f.linkTriangle.edges)).Reachable f g :=
  @Geometry.UnitDiskVoronoi.RadialDiagram.actualLink_boundary_faces_reachable m r centers
    model.radialDiagram hnoThree hnoFour hnoBoundary i f g hf hg

/-- Every original owner-cycle edge has exactly one actual face. -/
theorem BoundaryModel.actualLink_boundary_face_unique
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : BoundaryModel m r centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (i : Fin model.cycle.count) :
    ∃! f : ActualFace centers,
      s(model.cycle.owner i,
        model.cycle.owner (model.cycle.next i)) ∈ f.linkTriangle.edges :=
  @Geometry.UnitDiskVoronoi.RadialDiagram.actualLink_boundary_face_unique m r centers model.radialDiagram
    hnoThree hnoFour hnoBoundary i

noncomputable def BoundaryModel.actualLink_boundaryFace
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : BoundaryModel m r centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (i : Fin model.cycle.count) : ActualFace centers :=
  @Geometry.UnitDiskVoronoi.RadialDiagram.actualLink_boundaryFace m r centers model.radialDiagram
    hnoThree hnoFour hnoBoundary i

theorem BoundaryModel.actualLink_boundaryFace_incident
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : BoundaryModel m r centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (i : Fin model.cycle.count) :
    s(model.cycle.owner i,
      model.cycle.owner (model.cycle.next i)) ∈
        (model.actualLink_boundaryFace hnoThree hnoFour hnoBoundary i).linkTriangle.edges :=
  @Geometry.UnitDiskVoronoi.RadialDiagram.actualLink_boundaryFace_incident m r centers
    model.radialDiagram hnoThree hnoFour hnoBoundary i

/-- All real faces are connected by shared real edges.  First the boundary
faces connect through each boundary owner, then free-edge elimination rules
out any remaining face component without a boundary edge. -/
theorem BoundaryModel.actualLink_faces_connected
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : BoundaryModel m r centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k)) :
    (Geometry.FiniteComplex.FiniteLinkGraph.faceGraph
      (fun f : ActualFace centers => fun e => e ∈ f.linkTriangle.edges)).Connected :=
  @Geometry.UnitDiskVoronoi.RadialDiagram.actualLink_faces_connected m r centers model.radialDiagram
    hnoThree hnoFour hnoBoundary

/-- Every actual site belongs to a real face once there are at least two
sites.  Connectivity supplies an actual neighboring site, and the
previous theorem supplies their common actual face. -/
theorem BoundaryModel.actualLink_vertex_has_face
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : BoundaryModel m r centers) (hm : 2 ≤ m)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (i : Fin m) : ∃ f : ActualFace centers, i ∈ f.linkTriangle.vertices :=
  @Geometry.UnitDiskVoronoi.RadialDiagram.actualLink_vertex_has_face m r centers model.radialDiagram hm
    hnoThree hnoFour hnoBoundary i

/-- The generic graph's unordered-edge count is the existing actual Voronoi
edge count; converting a pair to a finite set is injective. -/
theorem actualLink_skeleton_edge_card {m : ℕ} (centers : Fin m → Point) :
    Nat.card (actualLinkSkeleton centers).edgeSet = (voronoiEdges centers).card :=
  @Geometry.UnitDiskVoronoi.actualLink_skeleton_edge_card m centers

theorem actualLink_face_card {m : ℕ} (centers : Fin m → Point) :
    Fintype.card (ActualFace centers) = (voronoiFaces centers).card :=
  @Geometry.UnitDiskVoronoi.actualLink_face_card m centers

theorem BoundaryModel.actualLink_euler
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : BoundaryModel m r centers)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l)) :
    Fintype.card (Fin m) + Fintype.card (ActualFace centers) =
      Nat.card (actualLinkSkeleton centers).edgeSet + 1 :=
  @Geometry.UnitDiskVoronoi.RadialDiagram.actualLink_euler m r centers model.radialDiagram hnoFour

/-- Once the genuine actual face adjacency graph is connected, the generic
split argument gives the link connectivity of every actual site. -/
theorem BoundaryModel.actualLink_connected_of_faceGraph
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : BoundaryModel m r centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (hfaces : (Geometry.FiniteComplex.FiniteLinkGraph.faceGraph
      (fun f : ActualFace centers => fun e => e ∈ f.linkTriangle.edges)).Connected)
    (v : Fin m) :
    ∀ a b, (actualLinkSkeleton centers).Adj v a → (actualLinkSkeleton centers).Adj v b →
      (triangleLinkGraph (fun f : ActualFace centers => f.linkTriangle) v).Reachable a b :=
  @Geometry.UnitDiskVoronoi.RadialDiagram.actualLink_connected_of_faceGraph m r centers
    model.radialDiagram hnoThree hnoFour hnoBoundary hfaces v

/-- Each actual site's Voronoi-neighbor link is connected. -/
theorem BoundaryModel.actualLink_connected
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : BoundaryModel m r centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (v : Fin m) :
    ∀ a b, (actualLinkSkeleton centers).Adj v a → (actualLinkSkeleton centers).Adj v b →
      (triangleLinkGraph (fun f : ActualFace centers => f.linkTriangle) v).Reachable a b :=
  @Geometry.UnitDiskVoronoi.RadialDiagram.actualLink_connected m r centers model.radialDiagram hnoThree
    hnoFour hnoBoundary v

/-- Public form with all general-position facts supplied by the actual
normalized covering already carried by the model. -/
theorem BoundaryModel.neighbor_link_connected
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : BoundaryModel m r centers) (v : Fin m) :
    ∀ a b, (actualLinkSkeleton centers).Adj v a → (actualLinkSkeleton centers).Adj v b →
      (triangleLinkGraph (fun f : ActualFace centers => f.linkTriangle) v).Reachable a b :=
  model.actualLink_connected model.normalized.no_three_collinear
    model.normalized.no_four_cocircular model.normalized.no_boundary_circumcenter v

theorem BoundaryModel.boundary_face_unique
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : BoundaryModel m r centers) (i : Fin model.cycle.count) :
    ∃! f : ActualFace centers,
      s(model.cycle.owner i,model.cycle.owner (model.cycle.next i)) ∈ f.linkTriangle.edges :=
  model.actualLink_boundary_face_unique model.normalized.no_three_collinear
    model.normalized.no_four_cocircular model.normalized.no_boundary_circumcenter i


end
end DiskCovering.N20.Lower.Classification.SupportedCycle
