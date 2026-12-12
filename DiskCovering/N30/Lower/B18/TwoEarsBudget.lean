module

public import DiskCovering.N30.Lower.B18.OriginalEarsTwo
public import DiskCovering.N30.Lower.Classification.B17Profile.Ten.Bills
meta import DiskCovering.N30.Lower.B18.OriginalEarsTwo
meta import DiskCovering.N30.Lower.Classification.B17Profile.Ten.Bills

@[expose] public section

namespace DiskCovering.N30.Lower.B18.TwoEars
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.N30.Lower.B18.OriginalEars B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

def tariff : ShortRate := ⟨⟨8.4,1.9005,1/2⟩,0.537,2.377,3.0735⟩

theorem checked : tariff.Accept:=by
  exact ⟨by norm_num [tariff],by norm_num [tariff],by norm_num [tariff],by native_decide,by native_decide,by native_decide⟩

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem core_floor (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) :
    2*Real.pi*8.9-14*1.9005-2*3.0735-(P.size:ℝ)*0.8224≤
      ∑ f∈layer M.diagram (Q M.diagram) 3,area f upperRadius := by
  let D:=M.diagram
  change 2*Real.pi*8.9-14*1.9005-2*3.0735-(P.size:ℝ)*0.8224≤∑ f∈layer D (Q D) 3,area f upperRadius
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have pay:=short_account D checked (independent_only M hm hb).1 M.root hU
  have ann:=annulus M (by norm_num [upperRadius,upperRadiusQ] : 0<upperRadius) hU.le P whole
  dsimp only at ann
  have hl1 : layer M.diagram (originalBlock M.root) 1 = layer D (Q D) 1 := by rw [whole]
  have hl2 : layer M.diagram (originalBlock M.root) 2 = layer D (Q D) 2 := by rw [whole]
  have hnc : ∀ f, normalizedChord M.diagram upperRadius (originalBlock M.root) f = normalizedChord D upperRadius (Q D) f :=
    fun f => by rw [whole]
  simp only [hl1,hl2,hnc] at ann
  have split:=layers D (fun f=>area f upperRadius)
  rw [total] at split
  change (layer D (Q D) 0).card=2 at two
  have hbD : D.B=18:=hb
  simp only [reserveAt,Finset.sum_sub_distrib,fixedAt,Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum,
    full_turns,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,two,hbD,Nat.cast_ofNat] at pay
  have eq : (∑ j,edgeCross D j)=Classification.OwnerAreaBudget.flux D:=rfl
  rw [eq] at pay
  norm_num [due,tariff] at pay ⊢
  linarith only [pay,ann,split]

theorem ten_faces (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (whole : originalBlock M.root=Q M.diagram) (size : P.size=10) :
    (layer M.diagram (Q M.diagram) 3).card=12 := by
  let D:=M.diagram
  have sites:=owner_partition D
  change D.B+(Q M.diagram).card=D.m at sites
  rw [←whole] at sites
  have cnt:=(Classification.PhysicalRim.original_counts D M.root M.deep
    (fun v h=>by rw [whole];exact (Finset.mem_sdiff.mp h).1) (by dsimp only [D] at sites; omega) P).1
  rw [core_card,←whole]
  dsimp only [D] at sites cnt ⊢
  omega

theorem deep_degrees (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (size : P.size=10)
    {z : Fin M.diagram.m} (deep : z∈deepSites M.diagram.center) :
    5≤(neighbors M.diagram.center z).card ∧ (neighbors M.diagram.center z).card≤7:=by
  let D:=M.diagram
  let k:=(neighbors D.center z).card
  have floor:=core_floor M P hm hb two whole
  rw [size] at floor
  have tax:=tax_area D (D.rho_lt.trans radius_lt_upperRadius)
  rw [ten_faces M P hm hb whole size] at tax
  have small : coreTax D<0.647:=by norm_num at floor tax;linarith only [floor,tax,Real.pi_gt_d6]
  have degrees:=star_le_core D deep
  change ((Classification.B16.Individual.StarPayments.credit k:ℕ):ℝ)/1000≤coreTax D at degrees
  have min : 4≤k:=interior_degree_at_least_four D.normalizedCover D.prepared.private_points z
    (mem_interiorSites.mp (Finset.mem_sdiff.mp deep).1)
  have max : k<10:=by
    by_contra! h
    have val : Classification.B16.Individual.StarPayments.credit k=2356:=by
      have gen : ∀ m : ℕ, 10≤m → Classification.B16.Individual.StarPayments.credit m=2356:=by
        intro m hm'
        unfold Classification.B16.Individual.StarPayments.credit;split <;> first | omega | simp [hm']
      exact gen k h
    rw [val] at degrees
    norm_num at degrees
    linarith only [degrees,small]
  change 5≤k ∧ k≤7
  interval_cases k
  · norm_num [Classification.B16.Individual.StarPayments.credit] at degrees; linarith only [degrees,small]
  · decide
  · decide
  · decide
  · norm_num [Classification.B16.Individual.StarPayments.credit] at degrees; linarith only [degrees,small]
  · norm_num [Classification.B16.Individual.StarPayments.credit] at degrees; linarith only [degrees,small]

end
end DiskCovering.N30.Lower.B18.TwoEars
