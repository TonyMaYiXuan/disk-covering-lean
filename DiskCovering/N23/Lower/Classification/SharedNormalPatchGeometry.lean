module

public import DiskCovering.N23.Lower.Classification.SharedEarCollisionGeometry
public import DiskCovering.N23.Lower.Classification.SharedEarPhase

@[expose] public section

/-! One original normal face and one original short patch whose ports
have the same owner. The mate fixes their common shallow vertex. All
points and all three witnesses below remain those of the given cover;
the two root-face phases and their signed turns are preserved. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U U_pos)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open scoped Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

structure SharedNormalPatch (hz : ShellNeighbors D S) where
  normal : NormalFace D S
  patch : PatchFace D S
  sharedPort : Fin 2
  matched : normalIndex D S normal.val normal.property=
    portEdge D S hz (mate D S (patch.val,sharedPort)).1
      (mate D S (patch.val,sharedPort)).2
  repeated : chargeOwner D S hz (.inl normal)=
    chargeOwner D S hz (.inr (patch,sharedPort))

instance {hz : ShellNeighbors D S} : DecidableEq (SharedNormalPatch D S hz) :=
  fun P Q => decidable_of_iff (P.normal=Q.normal ∧ P.patch=Q.patch ∧ P.sharedPort=Q.sharedPort) (by
    constructor
    · rcases P with ⟨normal,patch,sharedPort,matched,repeated⟩
      rcases Q with ⟨normalQ,patchQ,sharedPortQ,matchedQ,repeatedQ⟩
      rintro ⟨rfl,rfl,rfl⟩
      rfl
    · intro h
      exact ⟨congrArg SharedNormalPatch.normal h,congrArg SharedNormalPatch.patch h,congrArg SharedNormalPatch.sharedPort h⟩)

namespace SharedNormalPatch
variable {D S} {hz : ShellNeighbors D S} (P : SharedNormalPatch D S hz)

def of_collision (hB : D.B=14) (hd : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (n : NormalFace D S) (f : PatchFace D S)
    (j : Fin 2) (he : chargeOwner D S hz (.inl n)=chargeOwner D S hz (.inr (f,j))) :
    SharedNormalPatch D S hz where
  normal := n
  patch := f
  sharedPort := j
  matched := patch_collision_chargeEdge_eq_mate D S hz hB hd hq f j (.inl n)
    (by intro h; cases h) he.symm
  repeated := he

def otherPort (j : Fin 2) : Fin 2 := if j=0 then 1 else 0

theorem otherPort_ne (j : Fin 2) : j≠otherPort j := by
  fin_cases j <;> norm_num [otherPort]

theorem otherPort_eq {j k : Fin 2} (hjk : j≠k) : otherPort j=k := by
  fin_cases j <;> fin_cases k <;> norm_num [otherPort] at *

def normalEdge : Fin D.centralBoundary.size := normalIndex D S P.normal.val P.normal.property
def farPort : Fin 2 := otherPort P.sharedPort
def owner : Fin D.B := D.supportOwner P.normalEdge
def farOwner : Fin D.B := D.supportOwner (portEdge D S hz P.patch.val P.farPort)
def outer : Point := D.center (D.boundary.owner P.owner)
def point : Point := D.center (other P.patch.val P.sharedPort)
def normalEnd : Point := D.center (D.centralBoundary.vertex
  (if forward D S P.patch.val P.sharedPort then P.normalEdge else
    finRotate D.centralBoundary.size P.normalEdge))
def tip : Point := D.center (earVertex D S P.patch)
def farEnd : Point := D.center (other P.patch.val P.farPort)
def normalWitness : Point := D.witness (D.centralBoundary.outsideFace P.normalEdge)
def nearWitness : Point := D.witness (D.centralBoundary.outsideFace
  (portEdge D S hz P.patch.val P.sharedPort))
def farWitness : Point := D.witness (D.centralBoundary.outsideFace
  (portEdge D S hz P.patch.val P.farPort))
def arc : ℝ := (Energy.Analytic.RadialStrictVoronoiCover.arc D) P.owner
def farArc : ℝ := (Energy.Analytic.RadialStrictVoronoiCover.arc D) P.farOwner

theorem shared_owner : P.owner=D.supportOwner (portEdge D S hz P.patch.val P.sharedPort) :=
  P.repeated

theorem shared_arc : P.arc=portArc D S hz (P.patch.val,P.sharedPort) := congrArg (Energy.Analytic.RadialStrictVoronoiCover.arc D) P.shared_owner

theorem physical_arc : P.arc∈physicalDomain U := D.physical_arc _
theorem physical_far : P.farArc∈physicalDomain U := D.physical_arc _
theorem owner_radius : U*radialT U P.arc≤length P.outer := D.owner_radius_lower _
theorem far_witness_radius : U*(radialT U P.farArc-1)≤length P.farWitness :=
  D.support_witness_shadow_radius _

theorem far_witness_radius_at {b : ℝ}
    (hrad : U*radialT U b≤length (D.center (D.boundary.owner P.farOwner))) :
    U*(radialT U b-1)≤length P.farWitness := D.support_witness_shadow_radius_at _ hrad

private theorem point_index_forward (hf : forward D S P.patch.val P.sharedPort) :
    other P.patch.val P.sharedPort=D.centralBoundary.vertex
      (finRotate D.centralBoundary.size P.normalEdge) := by
  let p : Port D S := mate D S (P.patch.val,P.sharedPort)
  have hp : ¬forward D S p.1 p.2 :=
    fun h=>((mate_forward D S (P.patch.val,P.sharedPort)).mp h) hf
  have hend := (port_incident D S hz p.1 p.2).resolve_left
    (fun h=>hp ((port_forward_iff D S hz p.1 p.2).mpr h))
  have hm : P.normalEdge=portEdge D S hz p.1 p.2 := P.matched
  rw [hm]
  exact (mate_endpoint D S (P.patch.val,P.sharedPort)).symm.trans hend

private theorem point_index_backward (hf : ¬forward D S P.patch.val P.sharedPort) :
    other P.patch.val P.sharedPort=D.centralBoundary.vertex P.normalEdge := by
  let p : Port D S := mate D S (P.patch.val,P.sharedPort)
  have hp : forward D S p.1 p.2 := (mate_forward D S (P.patch.val,P.sharedPort)).mpr hf
  have hm : P.normalEdge=portEdge D S hz p.1 p.2 := P.matched
  rw [hm]
  exact (mate_endpoint D S (P.patch.val,P.sharedPort)).symm.trans
    ((port_forward_iff D S hz p.1 p.2).mp hp)

theorem normal_end_in_owner : sqDist P.outer P.normalEnd≤(2*U)^2 := by
  apply DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedEarSource.owner_edge
  rw [D.support_face_vertices]
  by_cases hf : forward D S P.patch.val P.sharedPort
  · simp [hf,normalEdge]
  · simp [hf,normalEdge]

theorem point_in_owner : sqDist P.outer P.point≤(2*U)^2 := by
  have h := DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedEarSource.owner_edge D
    (DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedEarSource.other_mem_outside D S hz P.patch P.sharedPort)
  rw [←P.shared_owner] at h
  exact h

theorem tip_in_owner (hf : ShortPatch D S hz P.patch) : sqDist P.outer P.tip≤(2*U)^2 := by
  have h := DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedEarSource.owner_edge D
    (DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedEarSource.ear_mem_outside D S hz P.patch hf P.sharedPort)
  rw [←P.shared_owner] at h
  exact h

theorem normal_witness_owner : sqDist P.normalWitness P.outer≤U^2 := by
  apply D.witness_rod_upper
  rw [D.support_face_vertices]
  simp [owner]

theorem normal_witness_end : sqDist P.normalWitness P.normalEnd≤U^2 := by
  apply D.witness_rod_upper
  rw [D.support_face_vertices]
  by_cases hf : forward D S P.patch.val P.sharedPort
  · simp [hf,normalEdge]
  · simp [hf,normalEdge]

theorem normal_witness_point : sqDist P.normalWitness P.point≤U^2 := by
  apply D.witness_rod_upper
  rw [D.support_face_vertices]
  by_cases hf : forward D S P.patch.val P.sharedPort
  · rw [P.point_index_forward hf]
    simp
  · rw [P.point_index_backward hf]
    simp

theorem near_witness_owner : sqDist P.nearWitness P.outer≤U^2 := by
  have h : sqDist P.nearWitness (D.center (D.boundary.owner
      (D.supportOwner (portEdge D S hz P.patch.val P.sharedPort))))≤U^2 := by
    apply D.witness_rod_upper
    rw [D.support_face_vertices]
    simp
  rw [←P.shared_owner] at h
  exact h

theorem near_witness_point : sqDist P.nearWitness P.point≤U^2 :=
  D.witness_rod_upper _ (DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedEarSource.other_mem_outside D S hz P.patch P.sharedPort)

theorem near_witness_tip (hf : ShortPatch D S hz P.patch) : sqDist P.nearWitness P.tip≤U^2 :=
  D.witness_rod_upper _ (DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedEarSource.ear_mem_outside D S hz P.patch hf P.sharedPort)

theorem far_witness_tip (hf : ShortPatch D S hz P.patch) : sqDist P.farWitness P.tip≤U^2 :=
  D.witness_rod_upper _ (DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedEarSource.ear_mem_outside D S hz P.patch hf P.farPort)

theorem far_witness_end : sqDist P.farWitness P.farEnd≤U^2 :=
  D.witness_rod_upper _ (DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedEarSource.other_mem_outside D S hz P.patch P.farPort)

theorem ear_turn : DiskCovering.Geometry.Basic.SignedAngle.turn P.point P.tip+DiskCovering.Geometry.Basic.SignedAngle.turn P.tip P.farEnd=
    DiskCovering.Geometry.Basic.SignedAngle.turn P.point P.farEnd :=
  DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedEarSource.short_ear_turn D S P.patch P.sharedPort P.farPort

theorem chord_phase : edgeLength P.point P.farEnd≤2*U*Real.sin (Real.pi*edgePhase D S P.patch.val) := by
  rw [chord_phase_reorder D S P.patch.val P.sharedPort P.farPort (otherPort_ne _)]
  dsimp only [point,farEnd]
  field_simp [U_pos.ne']
  exact le_rfl

theorem normal_view : edgeView D S P.normal.val=viewShare P.normalEnd P.point := by
  rw [edgeView_opposite,normal_opposite D S P.normal.val P.normal.property]
  by_cases hf : forward D S P.patch.val P.sharedPort
  · simp only [normalEnd,point,ite_eq_left hf,P.point_index_forward hf,normalEdge]
  · simp only [normalEnd,point,ite_eq_right hf,P.point_index_backward hf,normalEdge]
    unfold viewShare
    rw [DiskCovering.Geometry.Basic.VectorAngle.angle_symm]

theorem normal_capacity : viewShare P.normalEnd P.point≤E U P.arc (edgePhase D S P.normal.val) := by
  rw [←P.normal_view]
  exact DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.normal_capacity D S P.normal

theorem normal_capacity_at {a : ℝ} (ha : a∈physicalDomain U)
    (hrad : U*radialT U a≤length P.outer) :
    viewShare P.normalEnd P.point≤E U a (edgePhase D S P.normal.val) := by
  have hA : sqDist P.normalWitness (D.center (D.centralBoundary.vertex P.normalEdge))≤U^2 := by
    apply D.witness_rod_upper
    rw [D.support_face_vertices]
    simp
  have hB : sqDist P.normalWitness (D.center (D.centralBoundary.vertex
      (finRotate D.centralBoundary.size P.normalEdge)))≤U^2 := by
    apply D.witness_rod_upper
    rw [D.support_face_vertices]
    simp
  have h := viewShare_le_E (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1 hA hB
    (D.support_witness_shadow_radius_at P.normalEdge hrad)
  rw [←P.normal_view,edgeView_opposite,edgePhase_opposite,
    normal_opposite D S P.normal.val P.normal.property]
  exact h

theorem turns_le_abs : edgeTurn D S P.normal.val+edgeTurn D S P.patch.val≤
    |DiskCovering.Geometry.Basic.SignedAngle.turn P.normalEnd P.point+DiskCovering.Geometry.Basic.SignedAngle.turn P.point P.farEnd| := by
  have hp := patch_edgeTurn_signed_port D S P.patch P.sharedPort P.farPort (otherPort_ne _)
  rw [normal_edgeTurn_eq_rimTurn]
  change rimTurn D P.normalEdge+edgeTurn D S P.patch.val≤_
  by_cases hf : forward D S P.patch.val P.sharedPort
  · simp only [portSign,ite_eq_left hf,one_mul] at hp
    rw [hp]
    have hn : rimTurn D P.normalEdge=DiskCovering.Geometry.Basic.SignedAngle.turn P.normalEnd P.point := by
      simp only [rimTurn,normalEnd,point,ite_eq_left hf,P.point_index_forward hf]
    rw [hn]
    exact le_abs_self _
  · simp only [portSign,ite_eq_right hf,neg_one_mul] at hp
    rw [hp]
    have hdots := D.mixedCarrier_endpoint_dots ∅ P.normalEdge
    have hanti := DiskCovering.Geometry.Basic.SignedAngle.turn_antisymm_of_halfPlane hdots.2 hdots.1
    have hn : rimTurn D P.normalEdge= -DiskCovering.Geometry.Basic.SignedAngle.turn P.normalEnd P.point := by
      simp only [rimTurn,normalEnd,point,ite_eq_right hf,P.point_index_backward hf]
      linarith only [hanti]
    rw [hn]
    have h := neg_le_abs (DiskCovering.Geometry.Basic.SignedAngle.turn P.normalEnd P.point+DiskCovering.Geometry.Basic.SignedAngle.turn P.point P.farEnd)
    change -DiskCovering.Geometry.Basic.SignedAngle.turn P.normalEnd P.point- DiskCovering.Geometry.Basic.SignedAngle.turn P.point P.farEnd≤_
    linarith only [h]

end SharedNormalPatch
end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
