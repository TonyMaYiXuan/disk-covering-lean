module

public import DiskCovering.N30.Lower.Classification.B17Profile.Outer.Budget

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile (annulus core_card flux layer normalizedChord)
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification.BoundaryFacePrices DiskCovering.N30.Lower.Classification.ShortCaps DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.TwoFiveStars
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def coreTax := ∑ f∈layer D (Q D) 3,tax D.rho f
def ears := (layer D (Q D) 0).card

theorem layers (cost : D.Face→ℝ) :
    (∑ f∈layer D (Q D) 0,cost f)+(∑ f∈layer D (Q D) 1,cost f)+
      (∑ f∈layer D (Q D) 2,cost f)+(∑ f∈layer D (Q D) 3,cost f) = ∑ f,cost f := by
  simp only [layer,Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  have bound:= (Finset.card_le_card (Finset.inter_subset_left (s₂:=Q D) (s₁:=f.val))).trans f.card.le
  rcases (show (f.val∩Q D).card=0 ∨ (f.val∩Q D).card=1 ∨ (f.val∩Q D).card=2 ∨ (f.val∩Q D).card=3 by omega)
    with t|t|t|t <;> simp [t]

theorem total : (∑ f:D.Face,area f upperRadius)=DiskCovering.N30.Lower.Classification.OwnerAreaBudget.flux D/(2*upperRadius^2) := by
  have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have pr:=DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D
  apply (eq_div_iff (by positivity : 2*upperRadius^2≠0)).mpr
  rw [DiskCovering.N30.Lower.Classification.OwnerAreaBudget.flux_eq,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro f _
  unfold area
  field_simp [pr.ne',ur.ne']

theorem total_reserve : (∑ i,reserve D i)=DiskCovering.N30.Lower.Classification.OwnerAreaBudget.flux D/(2*upperRadius^2)-
    (Switch.SeventeenProfile.slope:ℝ)*(2*Real.pi)+(D.B:ℝ)*(Switch.SeventeenProfile.offset:ℝ) := by
  have hw:=DiskCovering.Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one D.boundary D.normalizedCover D.rho_half
  change (∑ i,DiskCovering.N30.Lower.Classification.OwnerTriangle.g D i/(2*Real.pi))=1 at hw
  rw [←Finset.sum_div] at hw
  have g : (∑ i,DiskCovering.N30.Lower.Classification.OwnerTriangle.g D i)=2*Real.pi:=by
    simpa only [one_mul] using (div_eq_iff (by positivity : 2*Real.pi≠0)).mp hw
  simp only [reserve,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_div,g,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,DiskCovering.N30.Lower.Classification.OwnerAreaBudget.flux]

theorem tax_area (hU : D.rho<upperRadius) :
    coreTax D+(∑ f∈layer D (Q D) 3,area f upperRadius)≤
      ((layer D (Q D) 3).card:ℝ)*(12990382/10000000) := by
  have pr:=DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D
  have maxA : maximumArea≤12990382/10000000 := by
    have sqrt : Real.sqrt 3≤17320509/10000000:=by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
      rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
      norm_num
    unfold maximumArea; linarith only [sqrt]
  have one (f : D.Face) : tax D.rho f+area f upperRadius≤12990382/10000000 := by
    have scale : area f upperRadius≤area f D.rho:=div_le_div_of_nonneg_left (abs_nonneg _)
      (by positivity) (by have h:=pow_le_pow_left₀ D.radius_nonneg hU.le 2; linarith only [h])
    unfold tax; linarith only [scale,maxA]
  have sum:=Finset.sum_le_sum (s:=layer D (Q D) 3) (fun f _=>one f)
  simpa only [coreTax,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] using sum

theorem star_le_core {z : Fin D.m} (hz : z∈deepSites D.center) :
    ((B16.Individual.StarPayments.credit (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center z).card:ℕ):ℝ)/1000 ≤
    coreTax D := by
  have hstar:=B16.Individual.StarPayments.star_credit D (mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1)
  apply hstar.trans
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro f hf
    have dis:=(Finset.mem_filter.mp (DiskCovering.N30.Lower.Classification.OwnerTriangle.star_central D hz hf)).2
    have inside : f.val⊆Q D:=fun a ha=>mem_interiorSites.mpr (Finset.disjoint_left.mp dis ha)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [Finset.inter_eq_left.mpr inside,f.card]⟩
  · exact fun f _ _=>tax_nonneg D.normalizedCover (DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D) f

theorem tax_nonnegative : 0≤coreTax D :=
  Finset.sum_nonneg (fun f _=>tax_nonneg D.normalizedCover (DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D) f)

variable {ρ : ℝ} (M : StrictModel ρ)

theorem tax_limit (hm : M.diagram.m=29) (hb : M.diagram.B=17)
    (P : Data M.diagram.center (originalBlock M.root)) (hall : originalBlock M.root=Q M.diagram)
    (count : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)).card+P.size=22)
    (k : P.size=9 ∨ P.size=10) :
    coreTax M.diagram+((ears M.diagram:ℕ):ℝ)*(51/100) <
      (if P.size=9 then 657/1000 else 18/100) := by
  let D:=M.diagram
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have pay:=all_paid D (mixed_span_seventeen D hb (by dsimp only [D]; omega) hU) M.root hU
  have ann : (∑ f∈layer D (Q D) 1,area f upperRadius)+(∑ f∈layer D (Q D) 2,area f upperRadius) ≤
      (∑ f∈layer D (Q D) 1,H D f)+(P.size:ℝ)*(8224/10000)-Real.pi := by
    have h0 := annulus M (by norm_num [upperRadius,upperRadiusQ] : 0<upperRadius) hU.le P hall
    dsimp only at h0
    have hl1 : layer M.diagram (originalBlock M.root) 1 = layer D (Q D) 1 := by rw [hall]
    have hl2 : layer M.diagram (originalBlock M.root) 2 = layer D (Q D) 2 := by rw [hall]
    have hnc : ∀ f, normalizedChord M.diagram upperRadius (originalBlock M.root) f = normalizedChord D upperRadius (Q D) f :=
      fun f => by rw [hall]
    simpa only [H,hl1,hl2,hnc] using h0
  have areas:=layers D (fun f=>area f upperRadius)
  rw [total] at areas
  rw [total_reserve,hb] at pay
  simp only [earCost,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at pay
  have taxes:=tax_area D hU
  have count' : (layer D (Q D) 3).card+P.size=22 := by
    rw [core_card,←hall]; exact count
  change coreTax D+((layer D (Q D) 0).card:ℝ)*(51/100)<_
  rcases k with h|h
  · have C : (layer D (Q D) 3).card=13:=by omega
    rw [C] at taxes; rw [h] at ann ⊢
    norm_num [Switch.SeventeenProfile.slope,Switch.SeventeenProfile.offset] at pay taxes ann ⊢
    linarith only [pay,taxes,ann,areas,Real.pi_gt_d6]
  · have C : (layer D (Q D) 3).card=12:=by omega
    rw [C] at taxes; rw [h] at ann ⊢
    norm_num [Switch.SeventeenProfile.slope,Switch.SeventeenProfile.offset] at pay taxes ann ⊢
    linarith only [pay,taxes,ann,areas,Real.pi_gt_d6]

theorem degree_six {z : Fin M.diagram.m} (hz : z∈deepSites M.diagram.center)
    (upper : (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center z).card≤8)
    (tax : coreTax M.diagram<207/1000) :
    (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center z).card=6 := by
  let d:=(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center z).card
  have lo : 4≤d:=DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four M.diagram.normalizedCover
    M.diagram.prepared.private_points z (mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1)
  have bill:=(star_le_core M.diagram hz).trans_lt tax
  change (B16.Individual.StarPayments.credit d:ℝ)/1000<207/1000 at bill
  change d≤8 at upper
  change d=6
  interval_cases d <;> first | rfl | norm_num [B16.Individual.StarPayments.credit] at bill

end
end DiskCovering.N30.Lower.Classification.B17Profile.Outer.SeventeenProfile
