module

public import DiskCovering.N23.Lower.Classification.SharedEarShadow
public import DiskCovering.N23.Lower.Classification.OriginEarChordDistance
public import DiskCovering.N23.Lower.Geometry.SharedEarPhaseLower

@[expose] public section

/-! The phase-sensitive shadow transported to original root faces.
The per-owner arc may be the original responsibility arc or that same
owner's full footprint; its actual radial inequality is kept explicit. -/

namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (U U_pos)
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le vsub)

open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem support_witness_shadow_radius_at (i : Fin D.centralBoundary.size) {a : ℝ}
    (ha : U*radialT U a ≤ length (D.center (D.boundary.owner (D.supportOwner i)))) :
    U*(radialT U a-1) ≤ length (D.witness (D.centralBoundary.outsideFace i)) := by
  have ho : D.boundary.owner (D.supportOwner i) ∈
      (D.centralBoundary.outsideFace i).val := by
    rw [D.support_face_vertices]
    simp
  have hr : length (vsub (D.center (D.boundary.owner (D.supportOwner i)))
      (D.witness (D.centralBoundary.outsideFace i))) ≤ U := by
    apply length_le_of_sq_le U_pos.le
    change sqDist (D.center (D.boundary.owner (D.supportOwner i)))
      (D.witness (D.centralBoundary.outsideFace i)) ≤ U^2
    exact (sqDist_swap _ _) ▸ D.witness_rod_upper _ ho
  have h := length_lower_of_near ha hr
  nlinarith only [h]

namespace OriginEarStar
variable (S : OriginStar D)

theorem normal_phase_shadow_at (f : NormalFace D S) {a η : ℝ}
    (ha : a ∈ physicalDomain U)
    (hrad : U*radialT U a ≤ length (D.center
      (D.boundary.owner (D.supportOwner (normalIndex D S f.val f.property)))))
    (hη : η ∈ Set.Icc (0 : ℝ) (3/10)) :
    edgeView D S f.val-η*edgePhase D S f.val ≤ pricedEnvelope .E U η a := by
  let i := normalIndex D S f.val f.property
  have hA : sqDist (D.witness (D.centralBoundary.outsideFace i))
      (D.center (D.centralBoundary.vertex i)) ≤ U^2 := by
    apply D.witness_rod_upper
    rw [D.support_face_vertices]
    simp
  have hB : sqDist (D.witness (D.centralBoundary.outsideFace i))
      (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i))) ≤ U^2 := by
    apply D.witness_rod_upper
    rw [D.support_face_vertices]
    simp
  have h := viewShare_le_E (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1 hA hB
    (D.support_witness_shadow_radius_at i hrad)
  have hc : edgeView D S f.val ≤ E U a (edgePhase D S f.val) := by
    rw [edgeView_opposite,edgePhase_opposite,normal_opposite D S f.val f.property]
    exact h
  exact (sub_le_sub_right hc _).trans
    (DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E ha hη (edgePhase_mem D S f.val))

theorem short_patch_phase_shadow_at (hz : ShellNeighbors D S)
    (f : PatchFace D S) (hf : ShortPatch D S hz f) {a b : ℝ}
    (ha : a ∈ physicalDomain U) (hb : b ∈ physicalDomain U)
    (hrad₀ : U*radialT U a ≤ length (D.center
      (D.boundary.owner (D.supportOwner (portEdge D S hz f.val 0)))))
    (hrad₁ : U*radialT U b ≤ length (D.center
      (D.boundary.owner (D.supportOwner (portEdge D S hz f.val 1))))) :
    edgeView D S f.val ≤ DiskCovering.N23.Lower.Geometry.SharedEarPhase.phasePort a (edgePhase D S f.val)+
      DiskCovering.N23.Lower.Geometry.SharedEarPhase.phasePort b (edgePhase D S f.val) := by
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
  have hrod : edgeLength (D.center (other f.val 0)) (D.center (other f.val 1)) ≤
      2*U*Real.sin (Real.pi*edgePhase D S f.val) := by
    rw [chord_phase_reorder D S f.val 0 1 (by decide)]
    field_simp [U_pos.ne']
    exact le_rfl
  exact DiskCovering.N23.Lower.Geometry.SharedEarPhase.short_ear_phase_bound ha hb (edgePhase_mem D S f.val)
    (D.support_witness_shadow_radius_at _ hrad₀) (D.support_witness_shadow_radius_at _ hrad₁)
    (D.witness_rod_upper (g 0) (hend 0)) (D.witness_rod_upper (g 0) (hear 0))
    (D.witness_rod_upper (g 1) (hear 1)) (D.witness_rod_upper (g 1) (hend 1)) hrod

theorem short_patch_phase_price_at (hz : ShellNeighbors D S)
    (f : PatchFace D S) (hf : ShortPatch D S hz f) {a b η : ℝ}
    (ha : a ∈ physicalDomain U) (hb : b ∈ physicalDomain U)
    (hrad₀ : U*radialT U a ≤ length (D.center
      (D.boundary.owner (D.supportOwner (portEdge D S hz f.val 0)))))
    (hrad₁ : U*radialT U b ≤ length (D.center
      (D.boundary.owner (D.supportOwner (portEdge D S hz f.val 1))))) :
    edgeView D S f.val-η*edgePhase D S f.val ≤
      DiskCovering.N23.Lower.Geometry.SharedEarShadow.port a+DiskCovering.N23.Lower.Geometry.SharedEarShadow.port b-
        η/2+η^2/(16*(8/125 : ℝ)) :=
  DiskCovering.N23.Lower.Geometry.SharedEarPhase.uniform_phase_price ha hb (edgePhase_mem D S f.val)
    (short_patch_phase_shadow_at D S hz f hf ha hb hrad₀ hrad₁)

theorem shared_phase_budget (hz : ShellNeighbors D S)
    (hshort : ∀ f : PatchFace D S,ShortPatch D S hz f)
    (a : Fin D.B → ℝ) (ha : ∀ o,a o ∈ physicalDomain U)
    (hrad : ∀ o,U*radialT U (a o) ≤ length (D.center (D.boundary.owner o)))
    {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) (3/10)) :
    1 ≤ (∑ f : NormalFace D S,pricedEnvelope .E U η
        (a (D.supportOwner (normalIndex D S f.val f.property))))+
      (∑ f : PatchFace D S,
        (DiskCovering.N23.Lower.Geometry.SharedEarShadow.port (a (D.supportOwner (portEdge D S hz f.val 0)))+
         DiskCovering.N23.Lower.Geometry.SharedEarShadow.port (a (D.supportOwner (portEdge D S hz f.val 1)))))+
      (2-(Fintype.card (PatchFace D S) : ℝ)/2)*η+
      (Fintype.card (PatchFace D S) : ℝ)*η^2/(16*(8/125 : ℝ)) := by
  have hn := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset (NormalFace D S))) =>
    normal_phase_shadow_at D S f (ha _) (hrad _) hη)
  have hp := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset (PatchFace D S))) =>
    short_patch_phase_price_at D S hz f (hshort f) (η:=η)
      (ha _) (ha _) (hrad _) (hrad _))
  have hd := edgeView_demand D S hz
  rw [sum_faces D S] at hd
  have hb := edgePhase_budget D S
  rw [sum_faces D S] at hb
  have hm := mul_le_mul_of_nonneg_left hb hη.1
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hn hp
  simp only [Finset.sum_add_distrib]
  rw [mul_add] at hm
  ring_nf at hp ⊢
  linarith only [hn,hp,hd,hm]

end OriginEarStar
end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
