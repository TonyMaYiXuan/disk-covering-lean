module

public import DiskCovering.N23.Lower.Classification.SharedEarPhase

@[expose] public section

/-! The unpriced N/P demand for arbitrary real arcs of the same actual
owners. In particular a selected cap endpoint may use its full original
disk footprint while the other owners keep their responsibility arcs. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U)
open DiskCovering.Geometry.Basic (length)

open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

def shadowValue (hz : ShellNeighbors D S) (a : Fin D.B → ℝ) (c : Charge D S) : ℝ :=
  match c with
  | .inl _ => DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal (a (chargeOwner D S hz c))
  | .inr _ => DiskCovering.N23.Lower.Geometry.SharedEarShadow.port (a (chargeOwner D S hz c))

def shadowCost (c : Charge D S) : ℝ :=
  match c with
  | .inl _ => 2063/10000
  | .inr _ => 73/400

theorem normal_shadow_at (f : NormalFace D S) {a : ℝ}
    (ha : a ∈ physicalDomain U)
    (hrad : U*radialT U a ≤ length (D.center
      (D.boundary.owner (D.supportOwner (normalIndex D S f.val f.property))))) :
    edgeView D S f.val ≤ DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal a := by
  rw [edgeView_opposite,normal_opposite D S f.val f.property]
  apply DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal_bound ha
    (D.support_witness_shadow_radius_at _ hrad)
  · apply D.witness_rod_upper
    rw [D.support_face_vertices]
    simp
  · apply D.witness_rod_upper
    rw [D.support_face_vertices]
    simp

theorem short_patch_shadow_at (hz : ShellNeighbors D S)
    (f : PatchFace D S) (hf : ShortPatch D S hz f) {a b : ℝ}
    (ha : a ∈ physicalDomain U) (hb : b ∈ physicalDomain U)
    (hrad₀ : U*radialT U a ≤ length (D.center
      (D.boundary.owner (D.supportOwner (portEdge D S hz f.val 0)))))
    (hrad₁ : U*radialT U b ≤ length (D.center
      (D.boundary.owner (D.supportOwner (portEdge D S hz f.val 1))))) :
    edgeView D S f.val ≤ DiskCovering.N23.Lower.Geometry.SharedEarShadow.port a+DiskCovering.N23.Lower.Geometry.SharedEarShadow.port b := by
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
    change edgeLength (D.center (other f.val 0)) (D.center (other f.val 1)) ≤ 2*D.rho at h
    linarith only [h,D.rho_lt]
  exact DiskCovering.N23.Lower.Geometry.SharedEarShadow.short_ear_bound ha hb
    (D.support_witness_shadow_radius_at _ hrad₀) (D.support_witness_shadow_radius_at _ hrad₁)
    (D.witness_rod_upper (g 0) (hend 0)) (D.witness_rod_upper (g 0) (hear 0))
    (D.witness_rod_upper (g 1) (hear 1)) (D.witness_rod_upper (g 1) (hend 1)) hrod

theorem shadow_demand_at (hz : ShellNeighbors D S)
    (hshort : ∀ f : PatchFace D S,ShortPatch D S hz f)
    (a : Fin D.B → ℝ) (ha : ∀ o,a o ∈ physicalDomain U)
    (hrad : ∀ o,U*radialT U (a o) ≤ length (D.center (D.boundary.owner o))) :
    1 ≤ ∑ c : Charge D S,shadowValue D S hz a c := by
  have hn := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset (NormalFace D S))) =>
    normal_shadow_at D S f (ha _) (hrad _))
  have hp := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset (PatchFace D S))) =>
    short_patch_shadow_at D S hz f (hshort f) (ha _) (ha _) (hrad _) (hrad _))
  have hd := edgeView_demand D S hz
  rw [sum_faces D S] at hd
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [shadowValue,chargeOwner,chargeEdge,Fin.sum_univ_two]
  linarith only [hn,hp,hd]

theorem shadow_value_affine (hz : ShellNeighbors D S) (a : Fin D.B → ℝ)
    (ha : ∀ o,a o ∈ physicalDomain U) (c : Charge D S) :
    shadowValue D S hz a c+a (chargeOwner D S hz c) ≤ shadowCost D S c := by
  cases c with
  | inl f =>
    have h := DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal_affine (ha (chargeOwner D S hz (.inl f)))
    change DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal _+_ ≤ 2063/10000
    linarith only [h]
  | inr p =>
    have h := DiskCovering.N23.Lower.Geometry.SharedEarShadow.port_affine (ha (chargeOwner D S hz (.inr p)))
    change DiskCovering.N23.Lower.Geometry.SharedEarShadow.port _+_ ≤ 73/400
    linarith only [h]

theorem shadow_cost_sum :
    (∑ c : Charge D S,shadowCost D S c) =
      (Fintype.card (NormalFace D S) : ℝ)*(2063/10000)+
      2*(Fintype.card (PatchFace D S) : ℝ)*(73/400) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [shadowCost,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
