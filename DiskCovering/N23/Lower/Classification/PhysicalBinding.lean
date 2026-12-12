module

public import DiskCovering.N23.Lower.Classification.CentralCount
public import DiskCovering.N23.Lower.Classification.CyclicLift
public import DiskCovering.N23.Lower.Geometry.AnchorArea
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
public import DiskCovering.Geometry.Radial.RadialCycleNeighbors
public import DiskCovering.N23.Lower.Geometry.CentralBoundarySupport
public import DiskCovering.Geometry.CentralPatch.CentralPatchSupport
public import DiskCovering.N23.Lower.Geometry.VoronoiAnnulusCutBoundary

@[expose] public section

/-! Physical labels are fixed before any finite topology quotient.
Anchor `i` is the switch from owner `i` to owner `next i`; hence its forward
gap is the responsibility arc of owner `next i`.  This one-step shift is
part of the source format and is not discarded by a dihedral reduction. -/
namespace DiskCovering.N23.Lower.Classification
open Root (gapCap)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped BigOperators Classical
noncomputable section

theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate
    {n : ℕ} {centers : Fin n → Point}
    (C : DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle centers)
    (i : Fin C.count) : C.next i = finRotate C.count i := by
  apply Fin.ext
  exact (DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i).symm

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

def firstSwitchTurn : ℝ :=
  D.boundary.turns ⟨1, by have h := D.boundary.count_pos; omega⟩

def normalizePoint (p : Point) : Point := rotatePoint (-D.firstSwitchTurn) p

theorem normalize_sqDist (p q : Point) :
    sqDist (D.normalizePoint p) (D.normalizePoint q) = sqDist p q :=
  DiskCovering.Geometry.Radial.BoundaryPhase.sqDist_rotatePoint _ _ _

def switchTurn (i : Fin (D.B + 1)) : ℝ :=
  if h : i.val < D.B then
    D.boundary.turns ⟨i.val + 1, by have hc : D.boundary.count = D.B := rfl; omega⟩ - D.firstSwitchTurn
  else 1

theorem switchTurn_castSucc (i : Fin D.B) :
    D.switchTurn i.castSucc = D.boundary.turns i.succ - D.firstSwitchTurn := by
  simp only [switchTurn, Fin.val_castSucc, dite_eq_left i.isLt]
  rfl

theorem switchTurn_zero : D.switchTurn 0 = 0 := by
  simp only [switchTurn, Fin.val_zero, dite_eq_left (show (0 : ℕ) < D.B from D.boundary.count_pos),
    zero_add, firstSwitchTurn]
  exact sub_self _

theorem switchTurn_last : D.switchTurn (Fin.last D.B) = 1 := by
  simp only [switchTurn, Fin.val_last, lt_self_iff_false, dite_false]

theorem switchTurn_gap (i : Fin D.B) :
    D.switchTurn i.succ - D.switchTurn i.castSucc = (Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.boundary.next i) := by
  rw [D.switchTurn_castSucc]
  by_cases hi : i.val + 1 < D.B
  · have hn : (D.boundary.next i).castSucc = i.succ := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt hi
    have hn' : (D.boundary.next i).succ =
        (⟨i.val + 1 + 1, by omega⟩ : Fin (D.B + 1)) := by
      apply Fin.ext
      change (i.val + 1) % D.B + 1 = _
      rw [Nat.mod_eq_of_lt hi]
    simp only [switchTurn, Fin.val_succ, dite_eq_left hi,
      Energy.Analytic.RadialStrictVoronoiCover.arc, hn, hn']
    ring
  · have hilast : i.val + 1 = D.B := by have h := i.isLt; omega
    have his : i.succ = Fin.last D.B := Fin.ext hilast
    have hn : D.boundary.next i = ⟨0, D.boundary.count_pos⟩ := by
      apply Fin.ext
      change (i.val + 1) % D.B = 0
      rw [hilast, Nat.mod_self]
    rw [his, D.switchTurn_last, D.boundary.period, hn]
    dsimp [Energy.Analytic.RadialStrictVoronoiCover.arc, firstSwitchTurn]
    ring

def physicalChart : DiskCovering.N23.Lower.Classification.CyclicLift.Chart D.B (gapCap : ℝ) where
  positive := D.boundary.count_pos
  turn := D.switchTurn
  initial := D.switchTurn_zero
  final := D.switchTurn_last
  adjacent := by
    intro i
    rw [D.switchTurn_gap]
    exact ⟨((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _).le, (D.arc_lt_gapCap _).le⟩

def physicalAnchor (i : Fin D.B) : Point := D.normalizePoint (D.boundary.switch i)

theorem physicalAnchor_eq (i : Fin D.B) :
    D.physicalAnchor i = D.physicalChart.point i := by
  change rotatePoint (-D.firstSwitchTurn)
    (boundaryPoint (D.boundary.turns i.succ)) = boundaryPoint (D.switchTurn i.castSucc)
  rw [DiskCovering.Geometry.Radial.BoundaryPhase.rotate_to_origin, D.switchTurn_castSucc]

theorem physicalAnchor_zero : D.physicalAnchor ⟨0, D.boundary.count_pos⟩ = (1, 0) := by
  rw [D.physicalAnchor_eq]
  change boundaryPoint (D.switchTurn 0) = (1, 0)
  rw [D.switchTurn_zero]
  simp [boundaryPoint]

/-- These are precisely the two anchor rods of the residual source row.
Their endpoints are the original physical owner labels, rotated together. -/
theorem physical_anchor_rods (i : Fin D.B) :
    sqDist (D.physicalAnchor i) (D.normalizePoint (D.center (D.boundary.owner i))) ≤
      D.rho ^ 2 ∧
    sqDist (D.physicalAnchor i)
      (D.normalizePoint (D.center (D.boundary.owner (D.boundary.next i)))) ≤ D.rho ^ 2 := by
  have hc := D.boundary.switch_cells i
  constructor
  · change sqDist (D.normalizePoint (D.boundary.switch i)) _ ≤ _
    rw [D.normalize_sqDist]
    exact cell_distance_le D.covering hc.1
  · change sqDist (D.normalizePoint (D.boundary.switch i)) _ ≤ _
    rw [D.normalize_sqDist]
    exact cell_distance_le D.covering hc.2

theorem physical_face_rod (f : D.Face) {i : Fin D.m} (hi : i ∈ f.val) :
    sqDist (D.normalizePoint (D.witness f)) (D.normalizePoint (D.center i)) ≤ D.rho ^ 2 := by
  rw [D.normalize_sqDist]
  exact D.witness_rods f hi

def supportOwner (i : Fin D.centralBoundary.size) : Fin D.B :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex D.boundary D.centralBoundary i

theorem supportOwner_eq (i : Fin D.centralBoundary.size) :
    D.boundary.owner (D.supportOwner i) = D.centralBoundary.support i :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq D.boundary D.centralBoundary i

theorem support_face_vertices (i : Fin D.centralBoundary.size) :
    (D.centralBoundary.outsideFace i).val =
      {D.centralBoundary.vertex i,
       D.centralBoundary.vertex (finRotate D.centralBoundary.size i),
       D.boundary.owner (D.supportOwner i)} := by
  rw [D.supportOwner_eq]
  exact D.centralBoundary.outside_vertices i

/-- Support is a property of a real face, rather than a selected radial
proxy.  Even if an owner occurs more than once, the face fixes its label. -/
theorem supportOwner_unique (i : Fin D.centralBoundary.size) (f : D.Face)
    (o : Fin D.B) (ho : D.boundary.owner o ∈ f.val)
    (ha : D.centralBoundary.vertex i ∈ f.val)
    (hb : D.centralBoundary.vertex (finRotate D.centralBoundary.size i) ∈ f.val) :
    D.supportOwner i = o := by
  apply D.owner_injective
  rw [D.supportOwner_eq]
  exact (DiskCovering.N23.Lower.Geometry.CentralPatchBoundary.Data.support_eq_of_outer_face (D := D.centralBoundary)) D.normalizedCover
    D.centralBlock_interior i f _ (D.boundary.owner_boundary o) ho ha hb

theorem support_rods (i : Fin D.centralBoundary.size) :
    let f := D.centralBoundary.outsideFace i
    sqDist (D.normalizePoint (D.witness f))
      (D.normalizePoint (D.center (D.centralBoundary.vertex i))) ≤ D.rho ^ 2 ∧
    sqDist (D.normalizePoint (D.witness f))
      (D.normalizePoint (D.center
        (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))) ≤ D.rho ^ 2 ∧
    sqDist (D.normalizePoint (D.witness f))
      (D.normalizePoint (D.center (D.boundary.owner (D.supportOwner i)))) ≤ D.rho ^ 2 := by
  dsimp only
  refine ⟨D.physical_face_rod _ ?_, D.physical_face_rod _ ?_, D.physical_face_rod _ ?_⟩ <;>
    rw [D.support_face_vertices] <;> simp

/-- The cut complex contains every actual exterior face.  Its additional
vertices are copies of the selected real owner and rim vertex only. -/
def annulusCut (i : Fin D.centralBoundary.size) :
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.Data D.center (fun f => ¬ f.val ⊆ D.centralBlock) :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.of_actual D.normalizedCover D.centralRoot
    D.centralRoot_not_shell D.all_deep_in_centralBlock
    D.three_le_originalBlock
    D.boundary D.rho_half D.centralBoundary i

theorem annulus_faces_complete (i : Fin D.centralBoundary.size) :
    (D.annulusCut i).faces.image (fun s => s.image (D.annulusCut i).collapse) =
      (Finset.univ.filter (fun f : D.Face => ¬ f.val ⊆ D.centralBlock)).image Subtype.val := by
  convert (D.annulusCut i).faces_complete

theorem annulus_boundary_complete (i : Fin D.centralBoundary.size) :
    (DiskCovering.N23.Lower.Geometry.VoronoiAnnulusCut.Data.boundary (D.annulusCut i)) =
      DiskCovering.N23.Lower.Geometry.VoronoiAnnulusCut.boundaryEdges D.boundary D.centralBoundary i :=
  DiskCovering.N23.Lower.Geometry.VoronoiAnnulusCut.computed_boundary D.normalizedCover D.centralRoot
    D.centralRoot_not_shell D.all_deep_in_centralBlock
    D.three_le_originalBlock
    D.boundary D.rho_half D.centralBoundary i

end StrictVoronoiCover

end
end DiskCovering.N23.Lower.Classification
