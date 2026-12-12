module

public import DiskCovering.N26.Lower.Residual.StarFaces

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.VoronoiInteriorLink Geometry.UnitDiskVoronoi.VoronoiStarBudget
open Geometry.UnitDiskVoronoi.VoronoiStarArea Geometry.UnitDiskVoronoi.VoronoiPositiveStar Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {c : Fin n → Point} {r : ℝ} {z : Fin n}
variable (h : NormalizedCover c r) (hp : PrivateWitnesses c r) (hz : z∈deepSites c)

def pairedFaces : Finset (VoronoiFace c) :=
  (Finset.univ.image (fun f : IncidentFace c z => f.val)) ∪
    (Finset.univ.image (fun f : IncidentFace c z => (partner h hp hz f).face))

private theorem pieces_disjoint :
    Disjoint (Finset.univ.image (fun f : IncidentFace c z => f.val))
      (Finset.univ.image (fun f : IncidentFace c z => (partner h hp hz f).face)) := by
  apply Finset.disjoint_left.mpr
  intro g hg
  obtain ⟨f,_,he⟩ := Finset.mem_image.mp hg
  intro hx
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
  have hzG : z∈g.val := he ▸ f.property
  exact (partner h hp hz i).outside (hi.symm ▸ hzG)

theorem paired_card : (pairedFaces h hp hz).card=2*(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors c z).card := by
  rw [pairedFaces,Finset.card_union_of_disjoint (pieces_disjoint h hp hz),
    Finset.card_image_of_injective _ Subtype.val_injective,
    Finset.card_image_of_injective _ (partner_injective h hp hz),
    Finset.card_univ,incident_card_eq_neighbor_card h (mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1)]
  omega

theorem paired_sum :
    ∑ f ∈ pairedFaces h hp hz, area f =
      ∑ f : IncidentFace c z, (area f.val + area (partner h hp hz f).face) := by
  rw [pairedFaces,Finset.sum_union (pieces_disjoint h hp hz),Finset.sum_add_distrib]
  rw [Finset.sum_image (fun i _ j _ e => Subtype.val_injective e),
    Finset.sum_image (fun i _ j _ e => partner_injective h hp hz e)]

/-- Every selected face contains two original nonowner sites. -/
theorem two_interior {f : VoronoiFace c} (hf : f ∈ pairedFaces h hp hz) :
    ∃ a∈f.val, ∃ b∈f.val, a≠b ∧ a∉unitBoundaryCells c ∧ b∉unitBoundaryCells c := by
  rcases Finset.mem_union.mp hf with hf|hf
  · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hf
    exact ⟨other p 0, other_mem p 0, other p 1, other_mem p 1, other_distinct p,
      deep_neighbor_interior hz (neighbor_of_corner h p 0),deep_neighbor_interior hz (neighbor_of_corner h p 1)⟩
  · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hf
    rw [(partner h hp hz p).shape]
    exact ⟨other p 0,by simp,other p 1,by simp,other_distinct p,
      deep_neighbor_interior hz (neighbor_of_corner h p 0),deep_neighbor_interior hz (neighbor_of_corner h p 1)⟩

theorem paired_four (hr : r ≤ workingUpper) (hd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors c z).card=4) :
    (∑ f ∈ pairedFaces h hp hz, area f)/workingUpper^2 ≤ 4*(4301/2000) := by
  have hzi := mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1
  have H := four_star_original h hzi hd
  have k : Fintype.card (IncidentFace c z) = 4 := (incident_card_eq_neighbor_card h hzi).trans hd
  have localTax (f : IncidentFace c z) : area (partner h hp hz f).face/workingUpper^2+
      (oppositeLength f)^2/(4*workingUpper^2) ≤ 4301/2000 := by
    have hh := original_face_square_tax h hr (partner h hp hz f).incident
    rwa [(partner h hp hz f).shared] at hh
  have cap := Finset.sum_le_sum (s:=Finset.univ) (fun f _ => localTax f)
  simp only [Finset.sum_add_distrib,←Finset.sum_div,Finset.sum_const,Finset.card_univ,k,nsmul_eq_mul] at cap
  have factor := div_le_div_of_nonneg_right H (by positivity : 0≤4*workingUpper^2)
  rw [paired_sum,Finset.sum_add_distrib,add_div]
  have hid (a:ℝ) : 4*a/(4*workingUpper^2)=a/workingUpper^2 := by field_simp [workingUpper_pos.ne']
  rw [hid] at factor
  norm_num at cap factor ⊢
  linarith only [cap,factor]

theorem paired_eight (hr : r ≤ workingUpper) (hd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors c z).card=8) :
    (∑ f ∈ pairedFaces h hp hz, area f)/workingUpper^2 ≤ 8*(1+Real.sqrt 2) := by
  have hzi := mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1
  have k : Fintype.card (IncidentFace c z)=8 := (incident_card_eq_neighbor_card h hzi).trans hd
  let a := Real.pi/4
  have ha : a∈Set.Icc (0:ℝ) (Real.pi/3) := ⟨by dsimp [a]; positivity,by dsimp [a]; linarith [Real.pi_pos]⟩
  have hp' : slope a=Real.sqrt 2/2 := by
    dsimp [Geometry.UnitDiskVoronoi.VoronoiStarArea.slope,a]; rw [Real.cos_pi_div_four]
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have hh : height a=(1+Real.sqrt 2)/2 := by
    dsimp [height,a]; rw [Real.sin_pi_div_four,Real.cos_pi_div_four]
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have bs := Finset.sum_le_sum (s:=Finset.univ) (fun (f : IncidentFace c z) _ =>
    pair_support h hr f (partner h hp hz f).incident (partner h hp hz f).shared ha
      (show 0≤slope a by rw [hp']; positivity))
  simp only [←Finset.sum_div,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib,
    angle_sum_eq_two_pi h hzi,Finset.sum_const,Finset.card_univ,k,nsmul_eq_mul,hh] at bs
  rw [paired_sum,Finset.sum_add_distrib]
  have turn : 2*Real.pi - 8*a = 0 := by dsimp [a]; ring
  norm_num only [Nat.cast_ofNat] at bs
  rw [turn,mul_zero,add_zero] at bs
  simp only [Across.incident] at bs
  norm_num at bs ⊢
  linarith only [bs]

end
end DiskCovering.N26.Lower.Residual.Star
