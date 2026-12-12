module

public import DiskCovering.N23.Lower.Classification.LocalEarTriangleCapacity
public import DiskCovering.N23.Lower.Geometry.SharedEarShadowPrice

@[expose] public section

/-! Bind the shared-ear shadows to the original extracted Voronoi
faces and their original outside witnesses. This interface works for
any origin star whose specified patches are short. -/

namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (U U_pos gapCap)
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le vsub)

open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem support_witness_shadow_radius (i : Fin D.centralBoundary.size) :
    U*(radialT U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i))-1) ≤
      length (D.witness (D.centralBoundary.outsideFace i)) := by
  have ho : D.boundary.owner (D.supportOwner i) ∈
      (D.centralBoundary.outsideFace i).val := by
    rw [D.support_face_vertices]
    simp only [Finset.mem_insert,Finset.mem_singleton,or_true]
  have hr : length (vsub (D.center (D.boundary.owner (D.supportOwner i)))
      (D.witness (D.centralBoundary.outsideFace i))) ≤ U := by
    apply length_le_of_sq_le U_pos.le
    change sqDist (D.center (D.boundary.owner (D.supportOwner i)))
      (D.witness (D.centralBoundary.outsideFace i)) ≤ U^2
    exact (sqDist_swap _ _) ▸ D.witness_rod_upper _ ho
  have h := length_lower_of_near (D.owner_radius_lower (D.supportOwner i)) hr
  nlinarith only [h]

theorem rim_shared_normal_shadow (i : Fin D.centralBoundary.size) :
    viewShare (D.center (D.centralBoundary.vertex i))
      (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i))) ≤
      DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i)) := by
  apply DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal_bound (D.physical_arc _)
    (D.support_witness_shadow_radius i)
  · apply D.witness_rod_upper
    rw [D.support_face_vertices]
    simp
  · apply D.witness_rod_upper
    rw [D.support_face_vertices]
    simp

namespace OriginEarStar
variable (S : OriginStar D)

theorem shared_normal_shadow (f : NormalFace D S) :
    edgeView D S f.val ≤ DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal
      ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (normalIndex D S f.val f.property))) := by
  rw [edgeView_opposite,normal_opposite D S f.val f.property]
  exact D.rim_shared_normal_shadow _

theorem shared_short_patch_shadow (hz : ShellNeighbors D S)
    (f : PatchFace D S) (hf : ShortPatch D S hz f) :
    edgeView D S f.val ≤
      DiskCovering.N23.Lower.Geometry.SharedEarShadow.port (portArc D S hz (f.val,0))+
      DiskCovering.N23.Lower.Geometry.SharedEarShadow.port (portArc D S hz (f.val,1)) := by
  let g := fun j : Fin 2 => D.centralBoundary.outsideFace (portEdge D S hz f.val j)
  have hend (j : Fin 2) : other f.val j ∈ (g j).val := by
    dsimp only [g]
    rw [D.support_face_vertices]
    rcases port_incident D S hz f.val j with h | h <;> rw [h] <;> simp
  have hear (j : Fin 2) : earVertex D S f ∈ (g j).val := by
    dsimp only [g]
    rw [D.support_face_vertices]
    rcases short_patch_port_endpoints D S hz f hf j with h | h
    · rw [h.2]
      simp
    · rw [h.1]
      simp
  have hrod : edgeLength (D.center (other f.val 0))
      (D.center (other f.val 1)) ≤ 2*U := by
    have h := D.face_edge_length f.val.val (other_mem f.val 0) (other_mem f.val 1)
    change edgeLength (D.center (other f.val 0)) (D.center (other f.val 1)) ≤
      2*D.rho at h
    linarith only [h,D.rho_lt]
  exact DiskCovering.N23.Lower.Geometry.SharedEarShadow.short_ear_bound
    (portArc_mem D S hz (f.val,0)) (portArc_mem D S hz (f.val,1))
    (D.support_witness_shadow_radius (portEdge D S hz f.val 0))
    (D.support_witness_shadow_radius (portEdge D S hz f.val 1))
    (D.witness_rod_upper (g 0) (hend 0)) (D.witness_rod_upper (g 0) (hear 0))
    (D.witness_rod_upper (g 1) (hear 1)) (D.witness_rod_upper (g 1) (hend 1)) hrod

theorem shared_shadow_budget (hz : ShellNeighbors D S)
    (hinj : Function.Injective D.supportOwner)
    (hshort : ∀ f : PatchFace D S,ShortPatch D S hz f) :
    1 ≤ (Fintype.card (NormalFace D S) : ℝ)*(2063/10000)+
      2*(Fintype.card (PatchFace D S) : ℝ)*(73/400)-1+
      ((D.B : ℝ)-(Fintype.card (NormalFace D S) : ℝ)-
        2*(Fintype.card (PatchFace D S) : ℝ))*(gapCap : ℝ) := by
  have hn := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset (NormalFace D S))) =>
    (shared_normal_shadow D S f).trans
      (DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal_affine (D.physical_arc _)))
  have hp := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset (PatchFace D S))) =>
    (shared_short_patch_shadow D S hz f (hshort f)).trans
      (add_le_add (DiskCovering.N23.Lower.Geometry.SharedEarShadow.port_affine (portArc_mem D S hz (f.val,0)))
        (DiskCovering.N23.Lower.Geometry.SharedEarShadow.port_affine (portArc_mem D S hz (f.val,1)))))
  have hd := edgeView_demand D S hz
  rw [sum_faces D S] at hd
  have ha := charged_deficit D S hz hinj
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at ha
  simp only [Fin.sum_univ_two,chargeOwner,chargeEdge] at ha
  simp only [portArc,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hn hp ha
  nlinarith only [hn,hp,hd,ha]

end OriginEarStar
end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
