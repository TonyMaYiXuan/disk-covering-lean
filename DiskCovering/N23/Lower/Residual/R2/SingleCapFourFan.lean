module

public import DiskCovering.N23.Lower.Residual.R2.SingleCapWindowAngles
public import DiskCovering.N23.Lower.Geometry.FourFanSingleCapExclusion

@[expose] public section

/-! Every actual four-step fan beside the single unit cap is excluded.
The six fixed rows consume the original owner windows, the actual
root mask and the actual root-phase demand. -/
namespace DiskCovering.N23.Lower.Residual.R2
open Root (gapCap)
open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N23.Lower.Residual.R2.SingleCapWindowModel Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound
open scoped BigOperators Classical
noncomputable section

theorem four_window_excludes {D : StrictVoronoiCover} {P : D.B15Ear}
    {F : SingleCapFrame P} (W : SingleCapWindow F false) : False := by
  have hout : W.outsideMass=W.arc 3+W.arc 4+W.arc 5+W.arc 6 := by
    norm_num [SingleCapWindow.outsideMass,outside,lastRole,Finset.sum_filter,Fin.sum_univ_succ]
    ring
  have h₁ : 1≤W.arc 0+W.mass+(W.arc 3+W.arc 4+W.arc 5+W.arc 6)+5*gapCap := by
    simpa only [Bool.false_eq_true,ite_false,hout] using W.first_resource
  have h₂ : 1≤cap (W.arc 0)+cap (W.arc 1)+W.arc 2+
      (W.arc 3+W.arc 4+W.arc 5+W.arc 6)+7*gapCap := by
    linarith only [W.second_resource]
  have h₃ : 1≤cap (W.arc 0)+cap (W.arc 1)+W.mass+
      (W.arc 3+W.arc 4+W.arc 5+W.arc 6)+4*gapCap := by
    simpa only [Bool.false_eq_true,ite_false,hout] using W.third_resource
  have hprice : (3/50 : ℝ)≤Real.pi*(8/125)/2 := by linarith [Real.pi_gt_three]
  obtain ⟨e,he⟩:=W.root_cases
  fin_cases e
  · by_cases hδ : W.mass≤(263/1000 : ℝ)
    · have hd:=W.normal_demand he (by norm_num : (123/1000 : ℝ)∈Set.Icc (0 : ℝ) (3/10))
      norm_num [Fin.sum_univ_succ] at hd
      apply DiskCovering.N23.Lower.Geometry.FourFanSingleCapExclusion.sevenShort
        (W.arc_physical 0) (W.arc_physical 1) (W.arc_physical 2)
        (W.arc_physical 3) (W.arc_physical 4) (W.arc_physical 5) (W.arc_physical 6)
        _ h₁ h₂ h₃ hδ
      linarith only [hd]
    · have hd:=W.mixed_demand he (W.four_height (le_of_not_ge hδ))
      norm_num [Fin.sum_univ_succ] at hd
      apply DiskCovering.N23.Lower.Geometry.FourFanSingleCapExclusion.sevenLong
        (W.arc_physical 0) (W.arc_physical 1) (W.arc_physical 2)
        (W.arc_physical 3) (W.arc_physical 4) (W.arc_physical 5) (W.arc_physical 6)
        _ h₁ h₂ h₃ W.four_mass_lt.le
      linarith only [hd]
  · have hd:=W.basic_demand he (by norm_num : (3/50 : ℝ)∈Set.Icc (0 : ℝ) (3/10)) hprice
    norm_num [Fin.sum_univ_succ,ports] at hd
    apply DiskCovering.N23.Lower.Geometry.FourFanSingleCapExclusion.sixCap
      (W.arc_physical 0) (W.arc_physical 1) (W.arc_physical 2)
      (W.arc_physical 3) (W.arc_physical 4) (W.arc_physical 5) (W.arc_physical 6)
      _ h₁ h₂ h₃ W.four_mass_lt.le
    linarith only [hd]
  · by_cases hδ : W.mass≤(263/1000 : ℝ)
    · have hd:=W.basic_demand he (by norm_num : (3/50 : ℝ)∈Set.Icc (0 : ℝ) (3/10)) hprice
      norm_num [Fin.sum_univ_succ,ports] at hd
      apply DiskCovering.N23.Lower.Geometry.FourFanSingleCapExclusion.sixTipShort
        (W.arc_physical 0) (W.arc_physical 1) (W.arc_physical 2)
        (W.arc_physical 3) (W.arc_physical 4) (W.arc_physical 5) (W.arc_physical 6)
        _ h₁ h₂ h₃ hδ
      linarith only [hd]
    · have hd:=W.tall_demand he (by norm_num : (3/50 : ℝ)∈Set.Icc (0 : ℝ) (3/10))
        hprice (W.four_height (le_of_not_ge hδ))
      norm_num [Fin.sum_univ_succ,ports] at hd
      apply DiskCovering.N23.Lower.Geometry.FourFanSingleCapExclusion.sixTipLong
        (W.arc_physical 0) (W.arc_physical 1) (W.arc_physical 2)
        (W.arc_physical 3) (W.arc_physical 4) (W.arc_physical 5) (W.arc_physical 6)
        _ h₁ h₂ h₃ W.four_mass_lt.le
      linarith only [hd]
  · have hd:=W.basic_demand he (by norm_num : (3/50 : ℝ)∈Set.Icc (0 : ℝ) (3/10)) hprice
    norm_num [Fin.sum_univ_succ,ports,lastRole] at hd
    apply DiskCovering.N23.Lower.Geometry.FourFanSingleCapExclusion.sixOutside
      (W.arc_physical 0) (W.arc_physical 1) (W.arc_physical 2)
      (W.arc_physical 3) (W.arc_physical 4) (W.arc_physical 5) (W.arc_physical 6)
      _ h₁ h₂ h₃ W.four_mass_lt.le
    linarith only [hd]

theorem single_cap_fans_le_three {D : StrictVoronoiCover} (P : D.B15Ear)
    (i : Fin D.centralBoundary.size) : D.fanLength i≤3 := by
  obtain ⟨F⟩:=single_cap_frame_exists P
  obtain ⟨j,rfl⟩:=F.rimEquiv.surjective i
  have hbound:=F.fan_bound j
  by_contra hn
  have hi : F.fan j=4 := by change ¬F.fan j≤3 at hn;omega
  obtain ⟨W⟩:=F.four_window j hi
  exact four_window_excludes W

end
end DiskCovering.N23.Lower.Residual.R2
