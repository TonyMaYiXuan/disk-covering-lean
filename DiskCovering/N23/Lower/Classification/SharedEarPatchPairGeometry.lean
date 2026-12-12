module

public import DiskCovering.N23.Lower.Classification.SharedEarCollisionGeometry
public import DiskCovering.N23.Lower.Geometry.SharedEarPatchPair
public import DiskCovering.N23.Lower.Geometry.SharedOwnerLens
public import DiskCovering.N23.Lower.Geometry.SharedEarTriangleSplit

@[expose] public section

/-! A pair consists of two original patch faces and their actual
repeated, mated ports. Its point and arc accessors never choose a new
geometric configuration. The constructor below proves the mate from
the original B14 owner collision. -/

namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U U_pos)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open scoped Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

structure SharedPatchPair (hz : ShellNeighbors D S) where
  left : PatchFace D S
  right : PatchFace D S
  leftPort : Fin 2
  rightPort : Fin 2
  distinct : left ≠ right
  matched : mate D S (left.val,leftPort)=(right.val,rightPort)
  repeated : chargeOwner D S hz (.inr (left,leftPort))=
    chargeOwner D S hz (.inr (right,rightPort))

instance {hz : ShellNeighbors D S} : DecidableEq (SharedPatchPair D S hz) :=
  fun P Q => decidable_of_iff (P.left=Q.left ∧ P.right=Q.right ∧ P.leftPort=Q.leftPort ∧ P.rightPort=Q.rightPort) (by
    constructor
    · rcases P with ⟨left,right,leftPort,rightPort,distinct,matched,repeated⟩
      rcases Q with ⟨leftQ,rightQ,leftPortQ,rightPortQ,distinctQ,matchedQ,repeatedQ⟩
      rintro ⟨rfl,rfl,rfl,rfl⟩
      rfl
    · intro h
      exact ⟨congrArg SharedPatchPair.left h,congrArg SharedPatchPair.right h,congrArg SharedPatchPair.leftPort h,congrArg SharedPatchPair.rightPort h⟩)

namespace SharedPatchPair
variable {D S} {hz : ShellNeighbors D S} (P : SharedPatchPair D S hz)

def otherPort (j : Fin 2) : Fin 2 := if j=0 then 1 else 0

theorem port_ne_other (j : Fin 2) : j ≠ otherPort j := by
  fin_cases j <;> norm_num [otherPort]

theorem forward_otherPort (f : Face D S) (j : Fin 2) :
    forward D S f (otherPort j) ↔ ¬forward D S f j := by
  fin_cases j
  · change forward D S f 1 ↔ ¬forward D S f 0
    exact forward_other D S f
  · change forward D S f 0 ↔ ¬forward D S f 1
    constructor
    · intro h0 h1
      exact ((forward_other D S f).mp h1) h0
    · intro h1
      by_contra h0
      exact h1 ((forward_other D S f).mpr h0)

def leftFar : Fin 2 := otherPort P.leftPort
def rightFar : Fin 2 := otherPort P.rightPort
def point : Point := D.center (other P.left.val P.leftPort)
def owner : Fin D.B := chargeOwner D S hz (.inr (P.left,P.leftPort))
def outer : Point := D.center (D.boundary.owner P.owner)
def leftTip : Point := D.center (earVertex D S P.left)
def rightTip : Point := D.center (earVertex D S P.right)
def leftEnd : Point := D.center (other P.left.val P.leftFar)
def rightEnd : Point := D.center (other P.right.val P.rightFar)
def leftWitness : Point := D.witness (D.centralBoundary.outsideFace
  (portEdge D S hz P.left.val P.leftFar))
def rightWitness : Point := D.witness (D.centralBoundary.outsideFace
  (portEdge D S hz P.right.val P.rightFar))
def nearLeftWitness : Point := D.witness (D.centralBoundary.outsideFace
  (portEdge D S hz P.left.val P.leftPort))
def nearRightWitness : Point := D.witness (D.centralBoundary.outsideFace
  (portEdge D S hz P.right.val P.rightPort))
def arc : ℝ := (Energy.Analytic.RadialStrictVoronoiCover.arc D) P.owner
def leftArc : ℝ := portArc D S hz (P.left.val,P.leftFar)
def rightArc : ℝ := portArc D S hz (P.right.val,P.rightFar)
def shallowRadius : ℝ := length P.point/U

theorem common_endpoint : other P.right.val P.rightPort=other P.left.val P.leftPort := by
  have h := mate_endpoint D S (P.left.val,P.leftPort)
  rw [P.matched] at h
  exact h

theorem physical_arc : P.arc ∈ physicalDomain U := D.physical_arc _
theorem physical_left : P.leftArc ∈ physicalDomain U := portArc_mem D S hz _
theorem physical_right : P.rightArc ∈ physicalDomain U := portArc_mem D S hz _
theorem owner_radius : U*radialT U P.arc ≤ length P.outer := D.owner_radius_lower _

theorem point_in_owner : sqDist P.outer P.point ≤ (2*U)^2 :=
  DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedEarSource.owner_edge D (DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedEarSource.other_mem_outside D S hz P.left P.leftPort)

theorem left_tip_in_owner (hshort : ShortPatch D S hz P.left) :
    sqDist P.outer P.leftTip ≤ (2*U)^2 :=
  DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedEarSource.owner_edge D (DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedEarSource.ear_mem_outside D S hz P.left hshort P.leftPort)

theorem right_tip_in_owner (hshort : ShortPatch D S hz P.right) :
    sqDist P.outer P.rightTip ≤ (2*U)^2 := by
  have h := DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedEarSource.owner_edge D
    (DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedEarSource.ear_mem_outside D S hz P.right hshort P.rightPort)
  change sqDist (D.center (D.boundary.owner
    (chargeOwner D S hz (.inr (P.right,P.rightPort))))) P.rightTip ≤ (2*U)^2 at h
  rw [←P.repeated] at h
  exact h

theorem radial_point_lower : radialT U P.arc-2 ≤ P.shallowRadius := by
  have h := length_lower_of_near P.owner_radius
    (length_le_of_sq_le (mul_nonneg (by norm_num : (0 : ℝ)≤2) U_pos.le) P.point_in_owner)
  apply (le_div_iff₀ U_pos).mpr
  nlinarith only [h]

theorem shallow_gt_one : 1 < P.shallowRadius := by
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial P.physical_arc).2.2.1
  linarith only [P.radial_point_lower,hT]

theorem left_witness_radius : U*(radialT U P.leftArc-1) ≤ length P.leftWitness :=
  D.support_witness_shadow_radius _

theorem right_witness_radius : U*(radialT U P.rightArc-1) ≤ length P.rightWitness :=
  D.support_witness_shadow_radius _

theorem left_witness_end : sqDist P.leftWitness P.leftEnd ≤ U^2 :=
  D.witness_rod_upper _ (DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedEarSource.other_mem_outside D S hz P.left P.leftFar)

theorem left_witness_tip (hshort : ShortPatch D S hz P.left) :
    sqDist P.leftWitness P.leftTip ≤ U^2 :=
  D.witness_rod_upper _ (DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedEarSource.ear_mem_outside D S hz P.left hshort P.leftFar)

theorem right_witness_end : sqDist P.rightWitness P.rightEnd ≤ U^2 :=
  D.witness_rod_upper _ (DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedEarSource.other_mem_outside D S hz P.right P.rightFar)

theorem right_witness_tip (hshort : ShortPatch D S hz P.right) :
    sqDist P.rightWitness P.rightTip ≤ U^2 :=
  D.witness_rod_upper _ (DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedEarSource.ear_mem_outside D S hz P.right hshort P.rightFar)

theorem near_left_owner : sqDist P.nearLeftWitness P.outer ≤ U^2 := by
  apply D.witness_rod_upper
  rw [D.support_face_vertices]
  simp [owner,chargeOwner,chargeEdge]

theorem near_right_owner : sqDist P.nearRightWitness P.outer ≤ U^2 := by
  have h : sqDist P.nearRightWitness (D.center (D.boundary.owner
      (chargeOwner D S hz (.inr (P.right,P.rightPort))))) ≤ U^2 := by
    apply D.witness_rod_upper
    rw [D.support_face_vertices]
    simp [chargeOwner,chargeEdge]
  rw [←P.repeated] at h
  exact h

theorem near_left_point : sqDist P.nearLeftWitness P.point ≤ U^2 :=
  D.witness_rod_upper _ (DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedEarSource.other_mem_outside D S hz P.left P.leftPort)

theorem near_right_point : sqDist P.nearRightWitness P.point ≤ U^2 := by
  have h := D.witness_rod_upper _ (DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedEarSource.other_mem_outside D S hz P.right P.rightPort)
  rw [P.common_endpoint] at h
  exact h

theorem near_left_tip (hshort : ShortPatch D S hz P.left) :
    sqDist P.nearLeftWitness P.leftTip ≤ U^2 :=
  D.witness_rod_upper _ (DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedEarSource.ear_mem_outside D S hz P.left hshort P.leftPort)

theorem near_right_tip (hshort : ShortPatch D S hz P.right) :
    sqDist P.nearRightWitness P.rightTip ≤ U^2 :=
  D.witness_rod_upper _ (DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedEarSource.ear_mem_outside D S hz P.right hshort P.rightPort)

theorem merged_tip_lens (hleft : ShortPatch D S hz P.left)
    (hright : ShortPatch D S hz P.right) (hsup : P.shallowRadius ≤ 3/2) :
    DiskCovering.Geometry.Basic.VectorAngle.angle P.leftTip P.rightTip ≤
      2*Real.arcsin (DiskCovering.N23.Lower.Geometry.SharedOwnerLens.ratio P.shallowRadius (radialT U P.arc)) := by
  have hS : length P.point=U*P.shallowRadius := by
    unfold shallowRadius
    field_simp [U_pos.ne']
  exact DiskCovering.N23.Lower.Geometry.SharedOwnerLens.merged_tip_bound U_pos P.shallow_gt_one hsup
    (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial P.physical_arc).2.2.1 hS P.owner_radius
    P.near_left_owner P.near_left_point (P.near_left_tip hleft)
    P.near_right_owner P.near_right_point (P.near_right_tip hright)

theorem left_chord : edgeLength P.point P.leftEnd ≤ 2*U :=
  DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedEarSource.patch_chord D S P.left P.leftPort P.leftFar

theorem right_chord : edgeLength P.point P.rightEnd ≤ 2*U := by
  have h := DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedEarSource.patch_chord D S P.right P.rightPort P.rightFar
  rw [P.common_endpoint] at h
  exact h

theorem left_turn : DiskCovering.Geometry.Basic.SignedAngle.turn P.leftEnd P.leftTip+
    DiskCovering.Geometry.Basic.SignedAngle.turn P.leftTip P.point=DiskCovering.Geometry.Basic.SignedAngle.turn P.leftEnd P.point :=
  DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedEarSource.short_ear_turn D S P.left P.leftFar P.leftPort

theorem right_turn : DiskCovering.Geometry.Basic.SignedAngle.turn P.point P.rightTip+
    DiskCovering.Geometry.Basic.SignedAngle.turn P.rightTip P.rightEnd=DiskCovering.Geometry.Basic.SignedAngle.turn P.point P.rightEnd := by
  have h := DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedEarSource.short_ear_turn D S P.right P.rightPort P.rightFar
  rw [P.common_endpoint] at h
  exact h

theorem turns_le_abs : edgeTurn D S P.left.val+edgeTurn D S P.right.val ≤
    |DiskCovering.Geometry.Basic.SignedAngle.turn P.leftEnd P.point+DiskCovering.Geometry.Basic.SignedAngle.turn P.point P.rightEnd| := by
  have hleft := patch_edgeTurn_signed_port D S P.left P.leftFar P.leftPort
    (port_ne_other P.leftPort).symm
  have hright := patch_edgeTurn_signed_port D S P.right P.rightPort P.rightFar
    (port_ne_other P.rightPort)
  rw [P.common_endpoint] at hright
  have hm := mate_forward D S (P.left.val,P.leftPort)
  rw [P.matched] at hm
  have hfar : forward D S P.left.val P.leftFar ↔ ¬forward D S P.left.val P.leftPort := by
    exact forward_otherPort P.left.val P.leftPort
  by_cases hsign : forward D S P.right.val P.rightPort
  · have hf : forward D S P.left.val P.leftFar := hfar.mpr (hm.mp hsign)
    simp only [portSign,ite_eq_left hf,one_mul] at hleft
    simp only [portSign,ite_eq_left hsign,one_mul] at hright
    rw [hleft,hright]
    exact le_abs_self _
  · have hf : ¬forward D S P.left.val P.leftFar := by
      intro h
      exact hsign (hm.mpr (hfar.mp h))
    simp only [portSign,ite_eq_right hf,neg_one_mul] at hleft
    simp only [portSign,ite_eq_right hsign,neg_one_mul] at hright
    rw [hleft,hright]
    have h := neg_le_abs (DiskCovering.Geometry.Basic.SignedAngle.turn P.leftEnd P.point+
      DiskCovering.Geometry.Basic.SignedAngle.turn P.point P.rightEnd)
    change -DiskCovering.Geometry.Basic.SignedAngle.turn P.leftEnd P.point - DiskCovering.Geometry.Basic.SignedAngle.turn P.point P.rightEnd ≤ _
    linarith only [h]

theorem coarse_bound (hleft : ShortPatch D S hz P.left)
    (hright : ShortPatch D S hz P.right) {σ : ℝ}
    (hσ : 1 < σ) (hσup : σ ≤ 17/8) (hσS : σ ≤ P.shallowRadius) :
    edgeTurn D S P.left.val+edgeTurn D S P.right.val ≤
      DiskCovering.N23.Lower.Geometry.SharedEarPatchPair.capacity σ P.arc P.leftArc P.rightArc := by
  have hS : U*σ ≤ length P.point := by
    have h := (le_div_iff₀ U_pos).mp hσS
    nlinarith only [h]
  exact P.turns_le_abs.trans (DiskCovering.N23.Lower.Geometry.SharedEarPatchPair.coarse_bound hσ hσup
    P.physical_arc P.physical_left P.physical_right hS P.owner_radius
    P.left_witness_radius P.right_witness_radius
    (P.left_tip_in_owner hleft) P.point_in_owner (P.right_tip_in_owner hright)
    P.left_witness_end (P.left_witness_tip hleft)
    (P.right_witness_tip hright) P.right_witness_end P.left_chord P.right_chord
    P.left_turn P.right_turn)

theorem sharp_bound (hleft : ShortPatch D S hz P.left)
    (hright : ShortPatch D S hz P.right) (hsup : P.shallowRadius ≤ 3/2) :
    edgeTurn D S P.left.val+edgeTurn D S P.right.val ≤
      DiskCovering.N23.Lower.Geometry.SharedEarTriangleSplit.capacity P.shallowRadius (radialT U P.arc)
        P.leftArc P.rightArc := by
  have hS : U*P.shallowRadius ≤ length P.point := by
    unfold shallowRadius
    field_simp [U_pos.ne']
    exact le_rfl
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial P.physical_arc).2.2.1
  have hscaled := mul_lt_mul_of_pos_left (show 2 < radialT U P.arc by linarith only [hT]) U_pos
  have hO : 2*U < length P.outer := by linarith only [P.owner_radius,hscaled]
  exact P.turns_le_abs.trans (DiskCovering.N23.Lower.Geometry.SharedEarTriangleSplit.bound
    P.shallow_gt_one hsup P.physical_left P.physical_right hS hO
    P.left_witness_radius P.right_witness_radius
    (P.left_tip_in_owner hleft) P.point_in_owner (P.right_tip_in_owner hright)
    P.left_witness_end (P.left_witness_tip hleft)
    (P.right_witness_tip hright) P.right_witness_end P.left_chord P.right_chord
    P.left_turn P.right_turn (P.merged_tip_lens hleft hright hsup))

end SharedPatchPair

theorem sharedPatchPair_of_collision (hz : ShellNeighbors D S)
    (hB : D.B=14) (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (f g : PatchFace D S) (j k : Fin 2) (hfg : f ≠ g)
    (he : chargeOwner D S hz (.inr (f,j))=chargeOwner D S hz (.inr (g,k))) :
    ∃ P : SharedPatchPair D S hz,P.left=f ∧ P.right=g ∧ P.leftPort=j ∧ P.rightPort=k := by
  exact ⟨⟨f,g,j,k,hfg,patch_collision_mate_b14 D S hz hB hd hq f g j k hfg he,he⟩,
    rfl,rfl,rfl,rfl⟩

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
