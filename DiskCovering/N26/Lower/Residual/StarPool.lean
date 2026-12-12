module

public import DiskCovering.N26.Lower.Residual.StarBudgets
public import DiskCovering.N26.Lower.Classification.ActualAnnulus

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.UnitDiskVoronoi.VoronoiStarArea Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N26.Lower.Classification Classification.ActualCentral
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {c : Fin n → Point} {r : ℝ} {C : BoundaryCycle c}

def pool (A : Frame c r C) : Finset (VoronoiFace c) :=
  Finset.univ.image (fun f : Geometry.CentralPatch.CentralPatchEuler.PatchFace c (originalBlock A.root) => f.val) ∪
    Finset.univ.image A.rim.outsideFace

theorem pool_card_le (A : Frame c r C) :
    (pool A).card+2 ≤ 2*(originalBlock A.root).card := by
  have h := Finset.card_union_le
    (Finset.univ.image (fun f : Geometry.CentralPatch.CentralPatchEuler.PatchFace c (originalBlock A.root) => f.val))
    (Finset.univ.image A.rim.outsideFace)
  rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_univ,
    Geometry.CentralPatch.CentralPatchEuler.face_card,Finset.card_image_of_injective _ A.rimFace_injective,
    Finset.card_univ,Fintype.card_fin] at h
  change _ ≤ 2*(originalBlock A.root).card
  have hc := A.faces
  unfold pool
  omega

theorem pool_contains_two (A : Frame c r C) (hfull : originalBlock A.root=interiorSites c)
    {f : VoronoiFace c} {a b : Fin n} (ha : a∈f.val) (hb : b∈f.val) (hab : a≠b)
    (hai : a∉unitBoundaryCells c) (hbi : b∉unitBoundaryCells c) : f∈pool A := by
  by_cases h : f.val⊆originalBlock A.root
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨(⟨f,h⟩ : Geometry.CentralPatch.CentralPatchEuler.PatchFace c (originalBlock A.root)),Finset.mem_univ _,rfl⟩)
  rcases A.exterior_cases hfull f h with own|⟨i,rfl⟩|⟨i,j,rfl⟩
  · exact False.elim (hai (own ha))
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  · have hm := A.middle_one_shell hfull i j
    have aa := Finset.mem_inter.mpr ⟨ha,mem_interiorSites.mpr hai⟩
    have bb := Finset.mem_inter.mpr ⟨hb,mem_interiorSites.mpr hbi⟩
    rw [hm,Finset.mem_singleton] at aa bb
    exact False.elim (hab (aa.trans bb.symm))

theorem paired_in_pool (A : Frame c r C) (hfull : originalBlock A.root=interiorSites c)
    (hp : PrivateWitnesses c r) {z : Fin n} (hz : z∈deepSites c) :
    pairedFaces A.diagram.normalized hp hz ⊆ pool A := by
  intro f hf
  obtain ⟨a,ha,b,hb,hab,hai,hbi⟩ := two_interior _ _ _ hf
  exact pool_contains_two A hfull ha hb hab hai hbi

private theorem pool_seventeen {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (A : Frame D.center D.rho D.boundary) (hb : D.B=17) (hm : D.m=26) :
    (pool A).card ≤ 16 := by
  have hn := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  change D.B+(interiorSites D.center).card=D.m at hn
  have he := pool_card_le A
  rw [full_at_seventeen D A hb hm] at he
  omega

/-- Bounds the original uncharged triangles after all maximal pure-owner caps
are stripped. The estimate charges the physical star and its injective partners
once, then charges only its actual complement in the central-and-rim face set. -/
theorem seventeen_upper {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (cap : R ≤ workingUpper)
    (A : Frame D.center D.rho D.boundary) (hb : D.B=17) (hm : D.m=26)
    {z : Fin D.m} (hz : z∈deepSites D.center)
    (hd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center z).card=4 ∨
      (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center z).card=8) :
    (∑ f ∈ pool A, area f)/workingUpper^2 ≤
      if (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center z).card=4 then
        4*(4301/2000) + 8*Geometry.UnitDiskVoronoi.VoronoiStarArea.A else 8*(1+Real.sqrt 2) := by
  let p := pairedFaces A.diagram.normalized D.prepared.private_points hz
  have hU := sq_pos_of_pos workingUpper_pos
  have hr := D.rho_lt.le.trans cap
  have hρ : D.rho^2 ≤ workingUpper^2 := by nlinarith only [mul_self_le_mul_self D.radius_nonneg hr]
  have incl : p⊆pool A := paired_in_pool A (full_at_seventeen D A hb hm) _ hz
  have remaining (f : VoronoiFace D.center) : area f/workingUpper^2 ≤ Geometry.UnitDiskVoronoi.VoronoiStarArea.A := by
    apply (div_le_iff₀ hU).2
    calc area f ≤ D.rho^2 * Geometry.UnitDiskVoronoi.VoronoiStarArea.A := DiskCovering.N26.Lower.Minimality.face_le_equilateral D.normalizedCover f
      _ ≤ workingUpper^2 * Geometry.UnitDiskVoronoi.VoronoiStarArea.A :=
        mul_le_mul_of_nonneg_right hρ DiskCovering.N26.Lower.Minimality.area_bounds.1
      _ = _ := mul_comm _ _
  have count := pool_seventeen D A hb hm
  have card : p.card=2*(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center z).card := paired_card _ _ _
  have rest := Finset.sum_le_sum (s:=pool A \ p) (fun f _ => remaining f)
  rw [Finset.sum_const,Finset.card_sdiff_of_subset incl,nsmul_eq_mul,←Finset.sum_div] at rest
  have split := Finset.sum_sdiff (f:=fun f : VoronoiFace D.center => area f) incl
  rw [←split,add_div]
  rcases hd with h4|h8
  · rw [ite_eq_left h4]
    have estimate := paired_four A.diagram.normalized D.prepared.private_points hz hr h4
    have hc : (pool A).card-p.card ≤ 8 := by omega
    have hc' : (((pool A).card-p.card : ℕ):ℝ) ≤ 8 := by exact_mod_cast hc
    linarith only [estimate,rest,mul_le_mul_of_nonneg_right hc' DiskCovering.N26.Lower.Minimality.area_bounds.1]
  · rw [ite_eq_right (by omega : ¬(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center z).card=4)]
    have hc : (pool A).card-p.card=0 := by omega
    rw [hc] at rest
    simp only [Nat.cast_zero,zero_mul] at rest
    have estimate : (∑ f ∈ p, area f)/workingUpper^2 ≤ 8*(1+Real.sqrt 2) :=
      paired_eight A.diagram.normalized D.prepared.private_points hz hr h8
    exact (add_le_add rest estimate).trans_eq (zero_add _)

/-- The single simultaneous lower budget that suffices for either degree. -/
theorem pooled_margin :
    max (4*(4301/2000) + 8*Geometry.UnitDiskVoronoi.VoronoiStarArea.A) (8*(1+Real.sqrt 2)) <
      2*Real.pi*(6249799/1000000)-17*(1167/1000) := by
  have h₂ : Real.sqrt 2 ≤ (1414214:ℝ)/1000000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  apply max_lt <;> linarith only [Real.pi_gt_d20,h₂,DiskCovering.N26.Lower.Minimality.area_bounds.2]

end
end DiskCovering.N26.Lower.Residual.Star
