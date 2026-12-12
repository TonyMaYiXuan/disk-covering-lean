module

public import DiskCovering.N30.Lower.Classification.OriginalMarks

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OneDeep.TwelveStar
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16.StarFaceGeometry B16.TwoFiveStars DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

/-- The twelve original core triangles share the same area budget with the
twelve outer SSO faces and the actual pure owner ears. -/
theorem tax_limit (hm : M.diagram.m=30) (hb : M.diagram.B=17)
    (full : originalBlock M.root=interiorSites M.diagram.center)
    (S : Classification.OriginalShape.Shape M P) (size : P.size=12) :
    coreTax M.diagram+(ears M.diagram:ℝ)*(51/100)<1825/1000 := by
  let D:=M.diagram
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have pay:=all_paid D (Classification.ShortCaps.mixed_span_seventeen D hb hm.le hU) M.root hU
  have ann:=annulus M (by norm_num [upperRadius,upperRadiusQ] : 0<upperRadius) hU.le P full
  dsimp only at ann
  have hl1 : layer M.diagram (originalBlock M.root) 1 = layer D (Q D) 1 := by rw [full]
  have hl2 : layer M.diagram (originalBlock M.root) 2 = layer D (Q D) 2 := by rw [full]
  have hnc : ∀ f, normalizedChord M.diagram upperRadius (originalBlock M.root) f = normalizedChord D upperRadius (Q D) f :=
    fun f => by rw [full]
  simp only [hl1,hl2,hnc] at ann
  change (∑ f∈layer D (Q D) 1,area f upperRadius)+(∑ f∈layer D (Q D) 2,area f upperRadius) ≤
    (∑ f∈layer D (Q D) 1,H D f)+(P.size:ℝ)*(8224/10000)-Real.pi at ann
  have areas:=layers D (fun f=>area f upperRadius)
  rw [total] at areas
  rw [total_reserve,hb] at pay
  simp only [earCost,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at pay
  have taxes:=tax_area D hU
  have part:=owner_partition D
  have block : (originalBlock M.root).card=13:=by dsimp only [D] at part;rw [full];omega
  have eq:=S.faces
  have core : (layer D (Q D) 3).card=12:=by change (layer M.diagram (interiorSites M.diagram.center) 3).card=12;rw [core_card,←full];omega
  change coreTax D+((layer D (Q D) 0).card:ℝ)*(51/100)<_
  rw [core] at taxes
  rw [size] at ann
  norm_num [Classification.B17Profile.Switch.SeventeenProfile.slope,Classification.B17Profile.Switch.SeventeenProfile.offset] at pay taxes ann ⊢
  linarith only [pay,taxes,ann,areas,Real.pi_gt_d6]

private theorem credit_big (k : ℕ) : Classification.B16.Individual.StarPayments.credit (k+10)=2356 := by
  change (if 10≤k+10 then 2356 else 0)=2356
  rw [ite_eq_left (by omega)]

theorem degree_and_ears (hm : M.diagram.m=30) (hb : M.diagram.B=17)
    (full : originalBlock M.root=interiorSites M.diagram.center)
    (S : Classification.OriginalShape.Shape M P) (size : P.size=12)
    {z : Fin M.diagram.m} (dz : z∈deepSites M.diagram.center) :
    (neighbors M.diagram.center z).card≤9 ∧
      ((neighbors M.diagram.center z).card=9 → ears M.diagram=0) := by
  let d:=(neighbors M.diagram.center z).card
  have cap:=tax_limit M P hm hb full S size
  have star:=star_le_core M.diagram dz
  change (Classification.B16.Individual.StarPayments.credit d:ℝ)/1000≤coreTax M.diagram at star
  have ear0 : 0≤(ears M.diagram:ℝ):=by positivity
  change d≤9 ∧ (d=9 → _)
  constructor
  · by_contra bad
    have big : 10≤d:=by omega
    have paid : Classification.B16.Individual.StarPayments.credit d=2356:=by
      have e : d=(d-10)+10:=by omega
      exact (congrArg Classification.B16.Individual.StarPayments.credit e).trans (credit_big (d-10))
    rw [paid] at star
    norm_num at star
    linarith only [star,cap,ear0]
  · intro nine
    rw [nine] at star
    norm_num [Classification.B16.Individual.StarPayments.credit] at star
    by_contra bad
    have one : 1≤(ears M.diagram:ℝ):=by exact_mod_cast (show 1≤ears M.diagram by omega)
    linarith only [star,cap,one]

end
end DiskCovering.N30.Lower.B17.OneDeep.TwelveStar
