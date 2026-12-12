module

public import DiskCovering.N23.Lower.Classification.R1PatchRimSharedEndpoint
public import DiskCovering.N23.Lower.Classification.SharedEarShadow
public import DiskCovering.N23.Lower.Geometry.SharedEarCollision

@[expose] public section

/-! Shared normal/patch shadows of the extracted B14 Voronoi cover.
The original collision determines the actual common root spoke. Every
radius, witness, common owner and sign below comes from that same cover.
-/

namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U U_pos)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open scoped Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

namespace SharedEarSource

theorem owner_edge {i : Fin D.centralBoundary.size} {v : Fin D.m}
    (hv : v ∈ (D.centralBoundary.outsideFace i).val) :
    sqDist (D.center (D.boundary.owner (D.supportOwner i))) (D.center v) ≤ (2*U)^2 := by
  have ho : D.boundary.owner (D.supportOwner i) ∈ (D.centralBoundary.outsideFace i).val := by
    rw [D.support_face_vertices]
    simp
  have hl := D.face_edge_length (D.centralBoundary.outsideFace i) ho hv
  have hlen : length (vsub (D.center (D.boundary.owner (D.supportOwner i)))
      (D.center v)) ≤ 2*U := by linarith only [hl,D.rho_lt]
  have hsq := (sq_le_sq₀ (length_nonneg _)
    (mul_nonneg (by norm_num : (0 : ℝ)≤2) U_pos.le)).mpr hlen
  rw [length_sq] at hsq
  exact hsq

theorem other_mem_outside (hz : ShellNeighbors D S) (f : PatchFace D S) (j : Fin 2) :
    other f.val j ∈ (D.centralBoundary.outsideFace (portEdge D S hz f.val j)).val := by
  rw [D.support_face_vertices]
  rcases port_incident D S hz f.val j with h | h <;> rw [h] <;> simp

theorem ear_mem_outside (hz : ShellNeighbors D S) (f : PatchFace D S)
    (hf : ShortPatch D S hz f) (j : Fin 2) :
    earVertex D S f ∈ (D.centralBoundary.outsideFace (portEdge D S hz f.val j)).val := by
  rw [D.support_face_vertices]
  rcases short_patch_port_endpoints D S hz f hf j with h | h
  · rw [h.2]
    simp
  · rw [h.1]
    simp

theorem short_ear_turn (f : PatchFace D S) (j k : Fin 2) :
    DiskCovering.Geometry.Basic.SignedAngle.turn (D.center (other f.val j)) (D.center (earVertex D S f))+
      DiskCovering.Geometry.Basic.SignedAngle.turn (D.center (earVertex D S f)) (D.center (other f.val k))=
      DiskCovering.Geometry.Basic.SignedAngle.turn (D.center (other f.val j)) (D.center (other f.val k)) := by
  obtain ⟨w,hw⟩ := S.outside_halfPlane (partner D S f).val (partner D S f).property.2
  have hmem (l : Fin 2) : other f.val l ∈ (partner D S f).val.val := by
    fin_cases l
    · exact partner_left D S f
    · exact partner_right D S f
  exact DiskCovering.Geometry.Basic.SignedAngle.turn_add_of_halfPlane (hw _ (hmem j))
    (hw _ (earVertex_spec D S f).1) (hw _ (hmem k))

theorem patch_chord (f : PatchFace D S) (j k : Fin 2) :
    edgeLength (D.center (other f.val j)) (D.center (other f.val k)) ≤ 2*U := by
  have h := D.face_edge_length f.val.val (other_mem f.val j) (other_mem f.val k)
  change edgeLength (D.center (other f.val j)) (D.center (other f.val k)) ≤ 2*D.rho at h
  linarith only [h,D.rho_lt]

private theorem port_end_of_not_forward (hz : ShellNeighbors D S)
    (p : Port D S) (hp : ¬forward D S p.1 p.2) :
    other p.1 p.2=D.centralBoundary.vertex
      (finRotate D.centralBoundary.size (portEdge D S hz p.1 p.2)) := by
  exact (port_incident D S hz p.1 p.2).resolve_left
    (fun h=>hp ((port_forward_iff D S hz p.1 p.2).mpr h))

theorem normal_patch_collision_bound (hz : ShellNeighbors D S)
    (hB : D.B=14) (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (n : NormalFace D S) (f : PatchFace D S) (hf : ShortPatch D S hz f)
    (j k : Fin 2) (hjk : j ≠ k)
    (he : chargeOwner D S hz (.inl n)=chargeOwner D S hz (.inr (f,j))) :
    edgeTurn D S n.val+edgeTurn D S f.val ≤
      DiskCovering.N23.Lower.Geometry.SharedEarCollision.normalPatch (portArc D S hz (f.val,j))
        (portArc D S hz (f.val,k)) := by
  let p : Port D S := mate D S (f.val,j)
  let i := normalIndex D S n.val n.property
  let O := D.center (D.boundary.owner (D.supportOwner i))
  let Wz := D.witness (D.centralBoundary.outsideFace i)
  let Wb := D.witness (D.centralBoundary.outsideFace (portEdge D S hz f.val k))
  have hne : (Sum.inr (f,j) : Charge D S) ≠ .inl n := by
    intro h
    cases h
  have hidx : i=portEdge D S hz p.1 p.2 :=
    patch_collision_chargeEdge_eq_mate D S hz hB hd hq f j (.inl n) hne he.symm
  have howner : D.supportOwner i=D.supportOwner (portEdge D S hz f.val j) := he
  have hrad : U*radialT U (portArc D S hz (f.val,j)) ≤ length O := by
    have h := D.owner_radius_lower (D.supportOwner i)
    have ha : (Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i)=portArc D S hz (f.val,j) := congrArg (Energy.Analytic.RadialStrictVoronoiCover.arc D) howner
    rw [ha] at h
    exact h
  have hWz : U*(radialT U (portArc D S hz (f.val,j))-1) ≤ length Wz := by
    have h := D.support_witness_shadow_radius i
    rw [howner] at h
    exact h
  have hWb := D.support_witness_shadow_radius (portEdge D S hz f.val k)
  have hOear : sqDist O (D.center (earVertex D S f)) ≤ (2*U)^2 := by
    have h := owner_edge D (ear_mem_outside D S hz f hf j)
    rw [←howner] at h
    exact h
  have hWbH := D.witness_rod_upper _ (ear_mem_outside D S hz f hf k)
  have hWbB := D.witness_rod_upper _ (other_mem_outside D S hz f k)
  have hleft : sqDist Wz (D.center (D.centralBoundary.vertex i)) ≤ U^2 := by
    apply D.witness_rod_upper
    rw [D.support_face_vertices]
    simp
  have hright : sqDist Wz (D.center (D.centralBoundary.vertex
      (finRotate D.centralBoundary.size i))) ≤ U^2 := by
    apply D.witness_rod_upper
    rw [D.support_face_vertices]
    simp
  have hOleft : sqDist O (D.center (D.centralBoundary.vertex i)) ≤ (2*U)^2 := by
    apply owner_edge
    rw [D.support_face_vertices]
    simp
  have hOright : sqDist O (D.center (D.centralBoundary.vertex
      (finRotate D.centralBoundary.size i))) ≤ (2*U)^2 := by
    apply owner_edge
    rw [D.support_face_vertices]
    simp
  have hendpoint : other p.1 p.2=other f.val j := mate_endpoint D S (f.val,j)
  have hturn := patch_edgeTurn_signed_port D S f j k hjk
  have hear := short_ear_turn D S f j k
  have hchord := patch_chord D S f j k
  by_cases hforward : forward D S f.val j
  · have hp : ¬forward D S p.1 p.2 :=
      fun h=>((mate_forward D S (f.val,j)).mp h) hforward
    have hS : other f.val j=D.centralBoundary.vertex (finRotate D.centralBoundary.size i) := by
      rw [hidx]
      exact hendpoint.symm.trans (port_end_of_not_forward D S hz p hp)
    have hcommon : sqDist Wz (D.center (other f.val j)) ≤ U^2 := by
      rw [hS]
      exact hright
    have hOS : sqDist O (D.center (other f.val j)) ≤ (2*U)^2 := by
      rw [hS]
      exact hOright
    have hb := DiskCovering.N23.Lower.Geometry.SharedEarCollision.normal_patch_bound
      (portArc_mem D S hz (f.val,j)) (portArc_mem D S hz (f.val,k))
      hrad hWz hWb hOleft hOS hOear hleft hcommon hWbH hWbB hchord hear
    have hn : edgeTurn D S n.val=DiskCovering.Geometry.Basic.SignedAngle.turn
        (D.center (D.centralBoundary.vertex i)) (D.center (other f.val j)) := by
      rw [normal_edgeTurn_eq_rimTurn,hS]
      rfl
    simp only [portSign,ite_eq_left hforward,one_mul] at hturn
    rw [hn,hturn]
    exact (le_abs_self _).trans hb
  · have hp : forward D S p.1 p.2 := (mate_forward D S (f.val,j)).mpr hforward
    have hS : other f.val j=D.centralBoundary.vertex i := by
      rw [hidx]
      exact hendpoint.symm.trans ((port_forward_iff D S hz p.1 p.2).mp hp)
    have hcommon : sqDist Wz (D.center (other f.val j)) ≤ U^2 := by
      rw [hS]
      exact hleft
    have hOS : sqDist O (D.center (other f.val j)) ≤ (2*U)^2 := by
      rw [hS]
      exact hOleft
    have hb := DiskCovering.N23.Lower.Geometry.SharedEarCollision.normal_patch_bound
      (portArc_mem D S hz (f.val,j)) (portArc_mem D S hz (f.val,k))
      hrad hWz hWb hOright hOS hOear hright hcommon hWbH hWbB hchord hear
    have hdots := D.mixedCarrier_endpoint_dots ∅ i
    have hanti := DiskCovering.Geometry.Basic.SignedAngle.turn_antisymm_of_halfPlane hdots.2 hdots.1
    have hn : edgeTurn D S n.val= -DiskCovering.Geometry.Basic.SignedAngle.turn
        (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))
        (D.center (other f.val j)) := by
      rw [normal_edgeTurn_eq_rimTurn,hS]
      change rimTurn D i= -DiskCovering.Geometry.Basic.SignedAngle.turn
        (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))
        (D.center (D.centralBoundary.vertex i))
      dsimp only [rimTurn]
      linarith only [hanti]
    simp only [portSign,ite_eq_right hforward,neg_one_mul] at hturn
    rw [hn,hturn]
    have heq : -DiskCovering.Geometry.Basic.SignedAngle.turn
          (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))
          (D.center (other f.val j))-
        DiskCovering.Geometry.Basic.SignedAngle.turn (D.center (other f.val j)) (D.center (other f.val k))=
        -(DiskCovering.Geometry.Basic.SignedAngle.turn
          (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))
          (D.center (other f.val j))+
        DiskCovering.Geometry.Basic.SignedAngle.turn (D.center (other f.val j)) (D.center (other f.val k))) := by ring
    change -DiskCovering.Geometry.Basic.SignedAngle.turn _ _-DiskCovering.Geometry.Basic.SignedAngle.turn _ _ ≤ _
    rw [heq]
    exact (neg_le_abs _).trans hb

end SharedEarSource
end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
