module

public import DiskCovering.N23.Lower.Residual.R2.SingleCapFourFan
public import DiskCovering.N23.Lower.Residual.R2.SingleCapAdjacentProjection
public import DiskCovering.N23.Lower.Residual.R2.SingleCapInternalArcs
public import DiskCovering.N23.Lower.Geometry.AdjacentThreeSingleCapExclusion

@[expose] public section

/-! The original adjacent three-step fan pair violates one of the
six supplied scalar comparisons. The long seven-root row retains the
same shared normal phase. The six-root tip row retains the two actual
internal-arc deficits or their proved same-tip radial consequence. -/
namespace DiskCovering.N23.Lower.Residual.R2
open Root (gapCap)
open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N23.Lower.Residual.R2.SingleCapWindowModel Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound
open scoped BigOperators Classical
noncomputable section

theorem adjacent_three_window_excludes {D : StrictVoronoiCover} {P : D.B15Ear}
    {F : SingleCapFrame P} (W : SingleCapWindow F true) : False := by
  have hout : W.outsideMass=W.arc 4+W.arc 5+W.arc 6 := by
    norm_num [SingleCapWindow.outsideMass,outside,lastRole,Finset.sum_filter,Fin.sum_univ_succ]
    ring
  have h₁ : 1≤W.arc 0+W.mass+(W.arc 4+W.arc 5+W.arc 6)+4*gapCap := by
    simpa only [ite_true,hout] using W.first_resource
  have h₂ : 1≤cap (W.arc 0)+cap (W.arc 1)+W.arc 2+W.arc 3+
      (W.arc 4+W.arc 5+W.arc 6)+7*gapCap := by
    linarith only [W.second_resource]
  have h₃ : 1≤cap (W.arc 0)+cap (W.arc 1)+W.mass+
      (W.arc 4+W.arc 5+W.arc 6)+3*gapCap := by
    simpa only [ite_true,hout] using W.third_resource
  have hΩ:=W.adjacent_mass_omega
  have hprice : (61/1000 : ℝ)≤Real.pi*(8/125)/2 := by linarith [Real.pi_gt_three]
  obtain ⟨e,he⟩:=W.root_cases
  fin_cases e
  · by_cases hδ : W.mass≤(401/1000 : ℝ)
    · have hd:=W.normal_demand he (by norm_num : (60893/500000 : ℝ)∈Set.Icc (0 : ℝ) (3/10))
      norm_num [Fin.sum_univ_succ] at hd
      apply DiskCovering.N23.Lower.Geometry.AdjacentThreeSingleCapExclusion.sevenShort
        (W.arc_physical 0) (W.arc_physical 1) (W.arc_physical 2)
        (W.arc_physical 3) (W.arc_physical 4) (W.arc_physical 5) (W.arc_physical 6)
        _ h₁ h₂ h₃ hΩ hδ
      linarith only [hd]
    · have hd:=W.shifted_normal_demand he
        (by norm_num : (11273/80000 : ℝ)∈Set.Icc (0 : ℝ) (3/10))
        (by norm_num : (1312094743/100000000000 : ℝ)∈Set.Icc (0 : ℝ) (3/10))
      norm_num [Fin.sum_univ_succ] at hd
      apply DiskCovering.N23.Lower.Geometry.AdjacentThreeSingleCapExclusion.sevenLong
        (W.arc_physical 0) (W.arc_physical 1) (W.arc_physical 2)
        (W.arc_physical 3) (W.arc_physical 4) (W.arc_physical 5) (W.arc_physical 6)
        _ h₁ h₂ h₃ hΩ (W.adjacent_projection_price he (le_of_not_ge hδ))
      linarith only [hd]
  · have hd:=W.basic_demand he (by norm_num : (61/1000 : ℝ)∈Set.Icc (0 : ℝ) (3/10)) hprice
    norm_num [Fin.sum_univ_succ,ports] at hd
    apply DiskCovering.N23.Lower.Geometry.AdjacentThreeSingleCapExclusion.sixCap
      (W.arc_physical 0) (W.arc_physical 1) (W.arc_physical 2)
      (W.arc_physical 3) (W.arc_physical 4) (W.arc_physical 5) (W.arc_physical 6)
      _ h₁ h₂ h₃ hΩ
    linarith only [hd]
  · by_cases hΔ : (3/1250 : ℝ)≤W.deficit
    · have hd:=W.basic_demand he (by norm_num : (61/1000 : ℝ)∈Set.Icc (0 : ℝ) (3/10)) hprice
      norm_num [Fin.sum_univ_succ,ports] at hd
      have h₂' : 1≤cap (W.arc 0)+cap (W.arc 1)+W.arc 2+W.arc 3+
          (W.arc 4+W.arc 5+W.arc 6)+7*gapCap-W.deficit := by
        linarith only [W.second_resource_deficit]
      apply DiskCovering.N23.Lower.Geometry.AdjacentThreeSingleCapExclusion.sixTipDeficit
        (W.arc_physical 0) (W.arc_physical 1) (W.arc_physical 2)
        (W.arc_physical 3) (W.arc_physical 4) (W.arc_physical 5) (W.arc_physical 6)
        _ h₁ h₂' h₃ hΩ hΔ
      linarith only [hd]
    · have hd:=W.tall_demand he (by norm_num : (61/1000 : ℝ)∈Set.Icc (0 : ℝ) (3/10))
        hprice (W.internal_deficit_height (le_of_not_ge hΔ))
      norm_num [Fin.sum_univ_succ,ports] at hd
      apply DiskCovering.N23.Lower.Geometry.AdjacentThreeSingleCapExclusion.sixTipTall
        (W.arc_physical 0) (W.arc_physical 1) (W.arc_physical 2)
        (W.arc_physical 3) (W.arc_physical 4) (W.arc_physical 5) (W.arc_physical 6)
        _ h₁ h₂ h₃ hΩ
      linarith only [hd]
  · have hd:=W.basic_demand he
      (by norm_num : (55551/1000000 : ℝ)∈Set.Icc (0 : ℝ) (3/10))
      (by linarith [Real.pi_gt_three] : (55551/1000000 : ℝ)≤Real.pi*(8/125)/2)
    norm_num [Fin.sum_univ_succ,ports,lastRole] at hd
    apply DiskCovering.N23.Lower.Geometry.AdjacentThreeSingleCapExclusion.sixOutside
      (W.arc_physical 0) (W.arc_physical 1) (W.arc_physical 2)
      (W.arc_physical 3) (W.arc_physical 4) (W.arc_physical 5) (W.arc_physical 6)
      _ h₁ h₂ h₃ hΩ
    linarith only [hd]

theorem single_cap_adjacent_sum_le_five {D : StrictVoronoiCover} (P : D.B15Ear)
    (i : Fin D.centralBoundary.size) :
    D.fanLength i+D.fanLength (finRotate D.centralBoundary.size i)≤5 := by
  have hi:=single_cap_fans_le_three P i
  have hj:=single_cap_fans_le_three P (finRotate D.centralBoundary.size i)
  by_contra hn
  have hi3 : D.fanLength i=3 := by omega
  have hj3 : D.fanLength (finRotate D.centralBoundary.size i)=3 := by omega
  obtain ⟨F⟩:=single_cap_frame_exists P
  obtain ⟨j,rfl⟩:=F.rimEquiv.surjective i
  have hnext : F.fan (finRotate 7 j)=3 := by
    change D.fanLength (F.rimIndex (finRotate 7 j))=3
    simpa only [F.rimIndex_next] using hj3
  obtain ⟨W⟩:=F.adjacent_three_window j hi3 hnext
  exact adjacent_three_window_excludes W

end
end DiskCovering.N23.Lower.Residual.R2
