module

public import DiskCovering.N23.Lower.Geometry.R1ClusterZeroEnvelope

@[expose] public section

/-! The coupled cluster function is concave on its complete closed
physical interval. Its radial growth and zero-price envelope bounds
are proved in the two imported files. No derivative, concavity or
optimizer premise is supplied by the numerical certificate consumer.
-/
namespace DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity
open Root (U)

open Energy.SupportCapacity
noncomputable section

def g (δ : ℝ) : ℝ := factor δ*F0 (arc δ)
def gFirst (δ : ℝ) : ℝ :=
  -eta*BFirst δ*F0 (arc δ)+factor δ*envelopeFirst .E U 0 (arc δ)/2
def gSecond (δ : ℝ) : ℝ :=
  factor δ*envelopeSecond .E U 0 (arc δ)/4-
    eta*BFirst δ*envelopeFirst .E U 0 (arc δ)-eta*BSecond δ*F0 (arc δ)

theorem g_first_formula (δ : ℝ) : gFirst δ=
    -(23/100 : ℝ)*BFirst δ*pricedEnvelope .E U 0 (arc δ)+
      (1-(23/100 : ℝ)*(B δ-207/2500))*envelopeFirst .E U 0 (arc δ)/2 := rfl

theorem continuousOn_g : ContinuousOn g domain := by
  have hfactor : Continuous factor := by
    exact continuous_const.sub ((continuous_B.sub (continuous_const (y := epsilon))).const_mul eta)
  have hF : ContinuousOn (fun δ=>F0 (arc δ)) domain :=
    (DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_continuousOn .E (by norm_num : (0 : ℝ)≤0)).comp
      continuous_arc.continuousOn (fun δ hδ=>⟨(arc_mem hδ).1,(arc_mem hδ).2.le⟩)
  exact hfactor.continuousOn.mul hF

theorem hasDerivAt_factor {δ : ℝ} (hδ : δ∈Set.Ioo (1/4 : ℝ) upper) :
    HasDerivAt factor (-eta*BFirst δ) δ := by
  have h := (hasDerivAt_const δ (1 : ℝ)).sub
    (((hasDerivAt_B hδ).sub_const epsilon).const_mul eta)
  convert h using 1 <;> first | rfl | ring

theorem hasDerivAt_g {δ : ℝ} (hδ : δ∈Set.Ioo (1/4 : ℝ) upper) :
    HasDerivAt g (gFirst δ) δ := by
  have hphysical := arc_mem ⟨hδ.1.le,hδ.2.le⟩
  have hF := (DiskCovering.N23.Lower.Geometry.EarCurvature.hasDerivAt_pricedEnvelope .E hphysical
    (by norm_num : (0 : ℝ)∈Set.Icc 0 (3/10))).comp δ (hasDerivAt_arc δ)
  have h := (hasDerivAt_factor hδ).mul hF
  convert h using 1 <;> first | rfl | (simp only [gFirst,F0,Function.comp_apply];ring)

theorem hasDerivAt_gFirst {δ : ℝ} (hδ : δ∈Set.Ioo (1/4 : ℝ) upper) :
    HasDerivAt gFirst (gSecond δ) δ := by
  have hphysical := arc_mem ⟨hδ.1.le,hδ.2.le⟩
  have hF := (DiskCovering.N23.Lower.Geometry.EarCurvature.hasDerivAt_pricedEnvelope .E hphysical
    (by norm_num : (0 : ℝ)∈Set.Icc 0 (3/10))).comp δ (hasDerivAt_arc δ)
  have hFfirst := (DiskCovering.N23.Lower.Geometry.EarCurvature.hasDerivAt_envelopeFirst .E hphysical
    (by norm_num : (0 : ℝ)∈Set.Icc 0 (3/10))).comp δ (hasDerivAt_arc δ)
  have h := (((hasDerivAt_BFirst hδ).mul hF).const_mul (-eta)).add
    (((hasDerivAt_factor hδ).mul hFfirst).div_const 2)
  convert h using 1
  · funext x
    simp only [gFirst,F0,Pi.add_apply,Pi.mul_apply,Function.comp_apply]
    ring
  · dsimp only [gSecond,F0,Function.comp_apply]
    ring

/-- The positive radial curvature pays the entire cross derivative.
The numerical comparison is 16*(1/10)>3/2 and is uniform in delta. -/
theorem gSecond_nonpos {δ : ℝ} (hδ : δ∈Set.Ioo (1/4 : ℝ) upper) :
    gSecond δ≤0 := by
  have hclosed : δ∈domain := ⟨hδ.1.le,hδ.2.le⟩
  have ha := arc_mem hclosed
  have hab := arc_bounds hclosed
  have hB1 := BFirst_nonneg hclosed
  have hB2 := BSecond_ge_sixteen_BFirst hδ
  have hB20 : 0≤BSecond δ := by linarith only [hB1,hB2]
  have hF := F0_lower ⟨ha.1,ha.2.le⟩
  have hF1 := F0_first_lower ⟨hab.1.le,hab.2⟩ ha
  have hF2 := F0_second_nonpos ⟨hab.1,ha.2⟩
  have ht := t_nonneg hclosed
  have hc := mul_le_mul_of_nonneg_right hF1 hB1
  have hr := mul_le_mul_of_nonneg_left hF hB20
  have hn := mul_nonpos_of_nonneg_of_nonpos ht hF2
  dsimp only [gSecond,eta]
  nlinarith only [hc,hr,hn,hB1,hB2]

/-- Endpoints are included through continuity. The root singularity
at upper is therefore never differentiated or assigned a finite slope. -/
theorem concaveOn_g : ConcaveOn ℝ domain g := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) continuousOn_g
    (fun δ hδ=>(hasDerivAt_g (by
      simpa only [domain,interior_Icc] using hδ)).hasDerivWithinAt)
    (fun δ hδ=>(hasDerivAt_gFirst (by
      simpa only [domain,interior_Icc] using hδ)).hasDerivWithinAt)
  intro δ hδ
  exact gSecond_nonpos (by simpa only [domain,interior_Icc] using hδ)

/-- A fixed interior point provides one global supporting line for
the entire actual cluster interval. The point certificate checks only
its value and slope; the global inequality is established here. -/
theorem g_le_tangent {δ0 δ : ℝ}
    (hδ0 : δ0∈Set.Ioo (1/4 : ℝ) upper) (hδ : δ∈domain) :
    g δ≤g δ0+gFirst δ0*(δ-δ0) := by
  have hδ0' : δ0∈domain := ⟨hδ0.1.le,hδ0.2.le⟩
  have hd := hasDerivAt_g hδ0
  by_cases hright : δ0<δ
  · have h := concaveOn_g.slope_le_of_hasDerivAt hδ0' hδ hright hd
    rw [slope_def_field] at h
    have hm := (div_le_iff₀ (sub_pos.mpr hright)).mp h
    linarith only [hm]
  · by_cases hleft : δ<δ0
    · have h := concaveOn_g.le_slope_of_hasDerivAt hδ hδ0' hleft hd
      rw [slope_def_field] at h
      have hm := (le_div_iff₀ (sub_pos.mpr hleft)).mp h
      nlinarith only [hm]
    · have he : δ=δ0 := le_antisymm (le_of_not_gt hright) (le_of_not_gt hleft)
      simp only [he,sub_self,mul_zero,add_zero,le_refl]

end
end DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity
