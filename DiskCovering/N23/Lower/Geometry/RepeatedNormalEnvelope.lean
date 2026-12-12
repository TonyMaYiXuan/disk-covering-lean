module

public import DiskCovering.N23.Lower.Geometry.NNEnvelope
public import DiskCovering.N23.Lower.Geometry.EarCurvature

@[expose] public section

/-! Full physical-arc concavity of the repeated-normal maximum.  Its
effective E radius is T/2, not T-1.  The proof uses the actual logarithmic
derivative ratio after this scaling.  For 0≤η≤3/10 it is at most 97/75,
whereas the original radial ratio is strictly greater than two.  No
Bernstein table, angular grid, weight search or E/J domain extension is
assumed. Both endpoints of the original physical interval are included. -/

namespace DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope
open Root (U)
open Energy.SupportCapacity
open scoped BigOperators
noncomputable section

def value (η a : ℝ) : ℝ := DiskCovering.N23.Lower.Geometry.NNEnvelope.H η (radialT U a)
def first (η a : ℝ) : ℝ := DiskCovering.N23.Lower.Geometry.NNEnvelope.HFirst η (radialT U a)*radialFirst U a
def second (η a : ℝ) : ℝ :=
  DiskCovering.N23.Lower.Geometry.NNEnvelope.HSecond η (radialT U a)*(radialFirst U a)^2+
    DiskCovering.N23.Lower.Geometry.NNEnvelope.HFirst η (radialT U a)*radialSecond U a

theorem price_bounds {η T : ℝ} (hT : 3<T) (hT4 : T<4)
    (hη : η∈Set.Icc (0 : ℝ) (3/10)) :
    1≤DiskCovering.N23.Lower.Geometry.NNEnvelope.Q η T ∧ η*(T-2)<1 := by
  have hT2 : T^2≤16 := by nlinarith
  have hrest:=mul_nonneg (sq_nonneg η) (sub_nonneg.mpr hT2)
  have hsmall:=mul_nonneg (show 0≤4*η by linarith [hη.1])
    (show 0≤1-3*η by linarith [hη.2])
  have hprod:=mul_nonneg hη.1 (show 0≤4-T by linarith)
  constructor
  · unfold DiskCovering.N23.Lower.Geometry.NNEnvelope.Q
    nlinarith only [hrest,hsmall]
  · nlinarith only [hprod,hη.2]

theorem ratio_le {η T : ℝ} (hT : 3<T) (hT4 : T<4)
    (hη : η∈Set.Icc (0 : ℝ) (3/10)) : DiskCovering.N23.Lower.Geometry.NNEnvelope.ratio η T≤97/75 := by
  have hT0 : 0<T := by linarith
  have hden : 0<T^2-4 := by nlinarith
  have hQ:=(price_bounds hT hT4 hη).1
  have hQ0 : 0<DiskCovering.N23.Lower.Geometry.NNEnvelope.Q η T := by linarith
  have h1 : (1 : ℝ)/T≤1/3 := one_div_le_one_div_of_le (by norm_num) hT.le
  have h2 : T/(T^2-4)≤3/5 := by
    apply (div_le_iff₀ hden).2
    nlinarith [sq_nonneg (T-3)]
  have hη2 : η^2≤9/100 := by nlinarith [hη.1,hη.2]
  have hn : T*η^2≤9/25 := by
    have hh:=mul_nonneg (show 0≤4-T by linarith) (sq_nonneg η)
    nlinarith only [hh,hη2]
  have h3 : T*η^2/DiskCovering.N23.Lower.Geometry.NNEnvelope.Q η T≤9/25 := by
    apply (div_le_iff₀ hQ0).2
    nlinarith only [hQ,hn]
  unfold DiskCovering.N23.Lower.Geometry.NNEnvelope.ratio
  linarith only [h1,h2,h3]

theorem radialRatio_gt_two {T k : ℝ} (hT : 0<T) (hk0 : 0<k) (hk1 : k<1) :
    2<radialRatio T k := by
  have hsq : 0≤(k-1/2)^2*(k+1) := mul_nonneg (sq_nonneg _) (by linarith)
  have hp : 0≤1-2*k+2*k^3 := by nlinarith
  have hk2 : k^2<1 := by nlinarith
  have hsmall : 0<k*(2-k^2) := mul_pos hk0 (by linarith)
  have hlarge:=mul_nonneg hT.le hp
  unfold radialRatio
  apply (lt_div_iff₀ (show 0<T*k*(1-k^2) by positivity)).mpr
  nlinarith only [hsmall,hlarge]

theorem comparison {η a : ℝ} (ha : a∈Set.Ioo 0 (maxArc U))
    (hη : η∈Set.Icc (0 : ℝ) (3/10)) :
    DiskCovering.N23.Lower.Geometry.NNEnvelope.ratio η (radialT U a)<radialRatio (radialT U a) (radialK U a) := by
  have hb:=DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1.le,ha.2.le⟩
  have hT:=hb.2.2.1
  have hk:=DiskCovering.N23.Lower.Geometry.EarCurvature.radial_interior ha
  have hlow:=ratio_le hT (by linarith [hb.2.1]) hη
  have hhigh:=radialRatio_gt_two (by linarith only [hT] : 0<radialT U a) hk.1 hk.2.1
  linarith only [hlow,hhigh]

theorem hasDerivAt_value {η a : ℝ} (ha : a∈Set.Ico 0 (maxArc U))
    (hη : η∈Set.Icc (0 : ℝ) (3/10)) : HasDerivAt (value η) (first η a) a := by
  have hb:=DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1,ha.2.le⟩
  have hp:=(price_bounds hb.2.2.1 (by linarith [hb.2.1]) hη).2
  exact (DiskCovering.N23.Lower.Geometry.NNEnvelope.hasDerivAt_H (by linarith [hb.2.2.1]) hη.1 hp).comp a
    (Energy.SupportCapacity.hasDerivAt_radialT DiskCovering.N23.Lower.Geometry.EarCurvature.upper_pos.ne' (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ha))

theorem hasDerivAt_first {η a : ℝ} (ha : a∈Set.Ico 0 (maxArc U))
    (hη : η∈Set.Icc (0 : ℝ) (3/10)) : HasDerivAt (first η) (second η a) a := by
  have hb:=DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1,ha.2.le⟩
  have hp:=(price_bounds hb.2.2.1 (by linarith [hb.2.1]) hη).2
  have h₁:=(DiskCovering.N23.Lower.Geometry.NNEnvelope.hasDerivAt_HFirst (by linarith [hb.2.2.1]) hη.1 hp).comp a
    (Energy.SupportCapacity.hasDerivAt_radialT DiskCovering.N23.Lower.Geometry.EarCurvature.upper_pos.ne' (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ha))
  have h₂:=Energy.SupportCapacity.hasDerivAt_radialFirst DiskCovering.N23.Lower.Geometry.EarCurvature.upper_pos.ne'
    (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ha)
  convert h₁.mul h₂ using 1 <;>
    first | rfl | (simp only [Function.comp_apply];unfold second;ring)

theorem second_neg {η a : ℝ} (ha : a∈Set.Ioo 0 (maxArc U))
    (hη : η∈Set.Icc (0 : ℝ) (3/10)) : second η a<0 := by
  have hb:=DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1.le,ha.2.le⟩
  have hQ:=(price_bounds hb.2.2.1 (by linarith [hb.2.1]) hη).1
  have hp:=DiskCovering.N23.Lower.Geometry.NNEnvelope.HFirst_neg (by linarith [hb.2.2.1]) (by linarith : 0<DiskCovering.N23.Lower.Geometry.NNEnvelope.Q η (radialT U a))
  have hc:=comparison ha hη
  have hfirst:=(DiskCovering.N23.Lower.Geometry.EarCurvature.radial_interior ha).2.2
  have hid : second η a=DiskCovering.N23.Lower.Geometry.NNEnvelope.HFirst η (radialT U a)*
      (radialRatio (radialT U a) (radialK U a)-DiskCovering.N23.Lower.Geometry.NNEnvelope.ratio η (radialT U a))*
        (radialFirst U a)^2 := by
    unfold second
    rw [DiskCovering.N23.Lower.Geometry.NNEnvelope.HSecond_eq (by linarith [hb.2.2.1]) (by linarith : 0<DiskCovering.N23.Lower.Geometry.NNEnvelope.Q η (radialT U a)),
      DiskCovering.N23.Lower.Geometry.EarCurvature.radialSecond_eq_ratio ha]
    ring
  rw [hid]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hp (sub_pos.mpr hc)) (sq_pos_of_pos hfirst)

theorem continuousOn_value {η : ℝ} (hη : 0≤η) :
    ContinuousOn (value η) (physicalDomain U) := by
  intro a ha
  have hT:=(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1
  exact ((DiskCovering.N23.Lower.Geometry.NNEnvelope.H_continuousAt (by linarith : 2<radialT U a) hη).comp
    (continuous_radialT U).continuousAt).continuousWithinAt

theorem concaveOn_value {η : ℝ} (hη : η∈Set.Icc (0 : ℝ) (3/10)) :
    ConcaveOn ℝ (physicalDomain U) (value η) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (continuousOn_value hη.1)
    (fun a ha=>(hasDerivAt_value (by
      have hi : a∈Set.Ioo 0 (maxArc U) := by simpa only [physicalDomain,interior_Icc] using ha
      exact ⟨hi.1.le,hi.2⟩) hη).hasDerivWithinAt)
    (fun a ha=>(hasDerivAt_first (by
      have hi : a∈Set.Ioo 0 (maxArc U) := by simpa only [physicalDomain,interior_Icc] using ha
      exact ⟨hi.1.le,hi.2⟩) hη).hasDerivWithinAt)
  intro a ha
  apply (second_neg ?_ hη).le
  simpa only [physicalDomain,interior_Icc] using ha

theorem value_le_tangent {η a₀ a : ℝ} (hη : η∈Set.Icc (0 : ℝ) (3/10))
    (ha₀ : a₀∈Set.Ico 0 (maxArc U)) (ha : a∈physicalDomain U) :
    value η a≤value η a₀+first η a₀*(a-a₀) := by
  have hc:=concaveOn_value hη
  have hd:=hasDerivAt_value ha₀ hη
  have ha₀' : a₀∈physicalDomain U := ⟨ha₀.1,ha₀.2.le⟩
  by_cases hr : a₀<a
  · have hs:=hc.slope_le_of_hasDerivAt ha₀' ha hr hd
    rw [slope_def_field] at hs
    have hm:=(div_le_iff₀ (sub_pos.mpr hr)).mp hs
    linarith
  · by_cases hl : a<a₀
    · have hs:=hc.le_slope_of_hasDerivAt ha ha₀' hl hd
      rw [slope_def_field] at hs
      have hm:=(le_div_iff₀ (sub_pos.mpr hl)).mp hs
      nlinarith
    · have he : a=a₀:=le_antisymm (le_of_not_gt hr) (le_of_not_gt hl)
      simp [he]

theorem maximum {η a u : ℝ} (ha : a∈physicalDomain U)
    (hη : η∈Set.Icc (0 : ℝ) (3/10)) (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    Ecore (radialT U a/2) (Real.pi*u)-2*η*u≤value η a := by
  have hb:=DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha
  exact DiskCovering.N23.Lower.Geometry.NNEnvelope.H_maximum (by linarith [hb.2.2.1]) hη.1
    (price_bounds hb.2.2.1 (by linarith [hb.2.1]) hη).2.le u hu

theorem first_nonpos {η a : ℝ} (ha : a∈Set.Ico 0 (maxArc U))
    (hη : η∈Set.Icc (0 : ℝ) (3/10)) : first η a≤0 := by
  have hb:=DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1,ha.2.le⟩
  have hQ:=(price_bounds hb.2.2.1 (by linarith [hb.2.1]) hη).1
  have hp:=DiskCovering.N23.Lower.Geometry.NNEnvelope.HFirst_neg (by linarith [hb.2.2.1]) (by linarith : 0<DiskCovering.N23.Lower.Geometry.NNEnvelope.Q η (radialT U a))
  have hs:=(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_trig ⟨ha.1,ha.2.le⟩).1
  have hT0 : 0<radialT U a := by linarith [hb.2.2.1]
  have hroot : 0≤radialRoot U a := Real.sqrt_nonneg _
  have hd : 0≤radialFirst U a := by unfold radialFirst;positivity
  exact mul_nonpos_of_nonpos_of_nonneg hp.le hd

/-- A rational slope interval is sufficient for a common slope -1.
This algebra spends the full physical endpoint and keeps the tangent
anchor explicit; it does not assume a pointwise fixed numerical price. -/
theorem common_slope_bound {η a₀ a A v ε : ℝ}
    (hη : η∈Set.Icc (0 : ℝ) (3/10)) (ha₀ : a₀∈Set.Ico 0 (maxArc U))
    (ha : a∈physicalDomain U) (hA : maxArc U≤A) (hv : value η a₀≤v)
    (hs0 : -1≤first η a₀) (hs1 : first η a₀≤-1+ε) (hε : 0≤ε) :
    value η a≤v+a₀+ε*(A-a₀)-a := by
  have ht:=value_le_tangent hη ha₀ ha
  have hAa : a≤A:=ha.2.trans hA
  have hA₀ : a₀≤A:=ha₀.2.le.trans hA
  by_cases hleft : a≤a₀
  · have hm:=mul_nonpos_of_nonneg_of_nonpos (show 0≤first η a₀+1 by linarith)
      (sub_nonpos.mpr hleft)
    have hn:=mul_nonneg hε (sub_nonneg.mpr hA₀)
    nlinarith only [ht,hv,hm,hn]
  · have haa : 0≤a-a₀:=sub_nonneg.mpr (le_of_not_ge hleft)
    have hm:=mul_le_mul_of_nonneg_right (show first η a₀+1≤ε by linarith) haa
    have hn:=mul_le_mul_of_nonneg_left (show a-a₀≤A-a₀ by linarith) hε
    nlinarith only [ht,hv,hm,hn]

end
end DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope
