module

public import DiskCovering.N23.Lower.Classification.R1OwnerCollision
public import DiskCovering.N23.Lower.Geometry.NNGeometry
public import DiskCovering.N23.Lower.Geometry.NNEnvelope
public import DiskCovering.N23.Lower.Geometry.EarCurvature

@[expose] public section

/-! Actual repeated-NN paths.  Signed turns, not the sum of unoriented
views, are combined before taking a capacity.  Both original face phases
remain in the root-star resource budget, while their common outer owner
contributes its physical arc exactly once. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U U_pos)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry

open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

def edgeTurn (f : Face D S) : ℝ :=
  DiskCovering.Geometry.Basic.SignedAngle.turn (D.center (opposite D S f).1) (D.center (opposite D S f).2)

theorem edgeTurn_le_edgeView (f : Face D S) : edgeTurn D S f≤edgeView D S f := by
  rw [edgeTurn,edgeView_opposite]
  exact (le_abs_self _).trans_eq (DiskCovering.Geometry.Basic.SignedAngle.abs_turn _ _)

theorem edgeTurn_sum (hz : ShellNeighbors D S) : (∑ f : Face D S,edgeTurn D S f)=1 := by
  have h:=starBoundary_turn_one D S hz
  rw [starBoundary_image,Finset.sum_image] at h
  · exact h
  · exact fun _ _ _ _ he=>opposite_injective D S he

/-- The structure records two existing normal faces. Its adjacency and
owner equality are discharged from the original fan structure below. -/
structure NormalPair where
  left : NormalFace D S
  right : NormalFace D S
  adjacent : normalIndex D S right.val right.property=
    finRotate D.centralBoundary.size (normalIndex D S left.val left.property)
  repeated : D.supportOwner (normalIndex D S left.val left.property)=
    D.supportOwner (normalIndex D S right.val right.property)

namespace NormalPair
variable {D S} (P : NormalPair D S)

def index : Fin D.centralBoundary.size:=normalIndex D S P.left.val P.left.property
def nextIndex : Fin D.centralBoundary.size:=finRotate D.centralBoundary.size P.index
def lastIndex : Fin D.centralBoundary.size:=finRotate D.centralBoundary.size P.nextIndex
def owner : Fin D.B:=D.supportOwner P.index
def arc : ℝ:=(Energy.Analytic.RadialStrictVoronoiCover.arc D) P.owner
def first : Point:=D.center (D.centralBoundary.vertex P.index)
def middle : Point:=D.center (D.centralBoundary.vertex P.nextIndex)
def last : Point:=D.center (D.centralBoundary.vertex P.lastIndex)
def outer : Point:=D.center (D.boundary.owner P.owner)
def delta : ℝ:=DiskCovering.N23.Lower.Geometry.NNGeometry.mergedPhase U P.first P.last

theorem right_index : normalIndex D S P.right.val P.right.property=P.nextIndex := P.adjacent

theorem support_next : D.supportOwner P.nextIndex=P.owner := by
  change D.supportOwner P.nextIndex=D.supportOwner P.index
  have h := P.repeated.symm
  rw [P.right_index] at h
  exact h

theorem left_ne_right : P.left≠P.right := by
  intro he
  have hi:=P.adjacent
  rw [←he] at hi
  have hn:=D.previous_ne_self P.nextIndex
  have hp : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary P.nextIndex=P.index :=
    (finRotate D.centralBoundary.size).symm_apply_apply P.index
  rw [hp] at hn
  exact hn hi

theorem zero_middle (hq : D.outsideCentral.card=0) : D.fanLength P.nextIndex=0 := by
  apply (D.fan_zero_iff_support_repeat hq P.nextIndex).2
  rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,show
    (finRotate D.centralBoundary.size).symm P.nextIndex=P.index from
      (finRotate D.centralBoundary.size).symm_apply_apply P.index,P.support_next]
  rfl

private theorem owner_edge {i : Fin D.centralBoundary.size} {v : Fin D.m}
    (hv : v∈(D.centralBoundary.outsideFace i).val) :
    sqDist (D.center (D.boundary.owner (D.supportOwner i))) (D.center v)≤(2*U)^2 := by
  have ho : D.boundary.owner (D.supportOwner i)∈(D.centralBoundary.outsideFace i).val := by
    rw [D.support_face_vertices]
    simp
  have hl:=D.face_edge_length (D.centralBoundary.outsideFace i) ho hv
  have hs:=length_sq (vsub (D.center (D.boundary.owner (D.supportOwner i))) (D.center v))
  have hn:=length_nonneg (vsub (D.center (D.boundary.owner (D.supportOwner i))) (D.center v))
  change (length (vsub (D.center (D.boundary.owner (D.supportOwner i)))
    (D.center v)))^2=sqDist _ _ at hs
  nlinarith [D.rho_lt,U_pos]

theorem first_in_owner_disk : sqDist P.outer P.first≤(2*U)^2 := by
  apply owner_edge
  rw [D.support_face_vertices]
  simp

theorem middle_in_owner_disk : sqDist P.outer P.middle≤(2*U)^2 := by
  dsimp only [outer,middle]
  rw [← P.support_next]
  apply owner_edge
  rw [D.support_face_vertices]
  simp

theorem last_in_owner_disk : sqDist P.outer P.last≤(2*U)^2 := by
  have h:=owner_edge (D:=D) (i:=P.nextIndex)
    (v:=D.centralBoundary.vertex P.lastIndex) (by rw [D.support_face_vertices];simp [lastIndex])
  rw [P.support_next] at h
  exact h

private theorem rim_length (i : Fin D.centralBoundary.size) :
    edgeLength (D.center (D.centralBoundary.vertex i))
      (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))≤2*U := by
  have ha : D.centralBoundary.vertex i∈(D.centralBoundary.outsideFace i).val := by
    rw [D.support_face_vertices];simp
  have hb : D.centralBoundary.vertex (finRotate D.centralBoundary.size i)∈
      (D.centralBoundary.outsideFace i).val := by rw [D.support_face_vertices];simp
  exact (D.face_edge_length (D.centralBoundary.outsideFace i) ha hb).trans
    (by linarith [D.rho_lt])

theorem first_chord : edgeLength P.first P.middle≤2*U := rim_length P.index
theorem last_chord : edgeLength P.middle P.last≤2*U := rim_length P.nextIndex

theorem physical_arc : P.arc∈physicalDomain U := D.physical_arc P.owner
theorem radial_gt_three : 3<radialT U P.arc := D.owner_radius_gt_three P.owner
theorem owner_radius : U*radialT U P.arc≤length P.outer := D.owner_radius_lower P.owner

theorem delta_mem : P.delta∈Set.Icc (0 : ℝ) (1/2) :=
  DiskCovering.N23.Lower.Geometry.NNGeometry.phase_mem (show 0<2*U by linarith [U_pos]) P.first P.last

theorem left_turn : edgeTurn D S P.left.val=DiskCovering.Geometry.Basic.SignedAngle.turn P.first P.middle := by
  rw [edgeTurn,normal_opposite D S P.left.val P.left.property]
  rfl

theorem right_turn : edgeTurn D S P.right.val=DiskCovering.Geometry.Basic.SignedAngle.turn P.middle P.last := by
  rw [edgeTurn,normal_opposite D S P.right.val P.right.property,P.right_index]
  rfl

theorem left_phase : edgePhase D S P.left.val=DiskCovering.N23.Lower.Geometry.NNGeometry.phase U P.first P.middle := by
  rw [edgePhase_opposite,normal_opposite D S P.left.val P.left.property]
  rfl

theorem right_phase : edgePhase D S P.right.val=DiskCovering.N23.Lower.Geometry.NNGeometry.phase U P.middle P.last := by
  rw [edgePhase_opposite,normal_opposite D S P.right.val P.right.property,P.right_index]
  rfl

theorem delta_le_phases : P.delta≤(edgePhase D S P.left.val+edgePhase D S P.right.val)/2 := by
  rw [P.left_phase,P.right_phase]
  exact DiskCovering.N23.Lower.Geometry.NNGeometry.merged_phase_le_average U_pos P.first_chord P.last_chord

theorem turn_telescope : edgeTurn D S P.left.val+edgeTurn D S P.right.val=
    DiskCovering.Geometry.Basic.SignedAngle.turn P.first P.last := by
  rw [P.left_turn,P.right_turn]
  apply DiskCovering.N23.Lower.Geometry.NNGeometry.two_turn_telescope (show 0≤2*U by linarith [U_pos])
    (show 2*U<length P.outer from by nlinarith [P.owner_radius,P.radial_gt_three,U_pos])
    P.first_in_owner_disk P.middle_in_owner_disk P.last_in_owner_disk

theorem geometric_net_bound {η : ℝ} (hη : 0≤η) :
    edgeTurn D S P.left.val+edgeTurn D S P.right.val-
      η*(edgePhase D S P.left.val+edgePhase D S P.right.val)≤
    Ecore (radialT U P.arc/2) (Real.pi*P.delta)-2*η*P.delta := by
  rw [P.left_turn,P.right_turn,P.left_phase,P.right_phase]
  exact DiskCovering.N23.Lower.Geometry.NNGeometry.net_two_turn_bound U_pos P.radial_gt_three hη
    P.first_in_owner_disk P.middle_in_owner_disk P.last_in_owner_disk P.owner_radius
    P.first_chord P.last_chord

/-- No remaining geometric premise: the NN envelope is evaluated on the
one original owner arc and the two original root-face phases. -/
theorem net_bound {η : ℝ} (hη : η∈Set.Icc (0 : ℝ) (3/10)) :
    edgeTurn D S P.left.val+edgeTurn D S P.right.val-
      η*(edgePhase D S P.left.val+edgePhase D S P.right.val)≤
    DiskCovering.N23.Lower.Geometry.NNEnvelope.H η (radialT U P.arc) := by
  have hT:=P.radial_gt_three
  have hThi:=(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial P.physical_arc).2.1
  have hm:=mul_le_mul_of_nonneg_left (sub_le_sub_right hThi.le 2) hη.1
  have hp : η*(radialT U P.arc-2)≤1 := by nlinarith [hη.2]
  exact (P.geometric_net_bound hη.1).trans
    (DiskCovering.N23.Lower.Geometry.NNEnvelope.H_maximum (by linarith) hη.1 hp P.delta P.delta_mem)

end NormalPair

/-- Repeated selected N owners are assigned to their original adjacent
rim edges. The ordering may reverse, but neither face nor owner changes. -/
theorem normalPair_of_collision (hz : ShellNeighbors D S)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    (f g : NormalFace D S) (hne : f≠g)
    (he : chargeOwner D S hz (.inl f)=chargeOwner D S hz (.inl g)) :
    ∃ P : NormalPair D S,
      (P.left=f ∧ P.right=g) ∨ (P.left=g ∧ P.right=f) := by
  have hn : (Sum.inl f : Charge D S)≠Sum.inl g := by
    intro hh
    exact hne (Sum.inl.inj hh)
  rcases selected_collision_zero D S hz hq hc hn he with h | h
  · have ha : normalIndex D S g.val g.property=
        finRotate D.centralBoundary.size (normalIndex D S f.val f.property) := h.2
    let P : NormalPair D S:=⟨f,g,ha,he⟩
    exact ⟨P,Or.inl ⟨rfl,rfl⟩⟩
  · have ha : normalIndex D S f.val f.property=
        finRotate D.centralBoundary.size (normalIndex D S g.val g.property) := h.2
    let P : NormalPair D S:=⟨g,f,ha,he.symm⟩
    exact ⟨P,Or.inr ⟨rfl,rfl⟩⟩

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
