module

public import DiskCovering.N23.Lower.Geometry.SharedEarShadow
public import DiskCovering.N23.Lower.Geometry.NormalizedRadialRoot
public import DiskCovering.Energy.SupportCapacity.SupportCapacityThird

@[expose] public section

/-! Full physical-domain concavity of the new shared-ear shadow. The
wide profile uses the exact stronger radial-ratio identity already
proved for the normalized radial root. This includes the singular
right endpoint by continuity. -/

namespace DiskCovering.N23.Lower.Geometry.SharedEarShadow
open Root (U U_pos)

open Energy.SupportCapacity
noncomputable section

def normalFirst (a : ℝ) : ℝ := basicFirst .F U a
def wideFirst (a : ℝ) : ℝ := basicFirst .C U a
def wideSecond (a : ℝ) : ℝ := basicSecond .C U a
def portFirst (a : ℝ) : ℝ := (wideFirst a+normalFirst a)/4

private theorem wide_eq_profile : wide = profile 1 2 ∘ radialT U := by
  funext a
  simp only [Function.comp_apply,wide,basicCapacity,Energy.SupportCapacity.BasicKind.shift,Energy.SupportCapacity.BasicKind.span,
    Nat.cast_one,Nat.cast_ofNat]

theorem wide_ratio_lt {a : ℝ} (ha : a ∈ Set.Ioo 0 (maxArc U)) :
    profileRatio 1 2 (radialT U a) <
      radialRatio (radialT U a) (radialK U a) := by
  let T := radialT U a
  have hT : 3 < T := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1.le,ha.2.le⟩).2.2.1
  have h1 : 0 < T-1 := by linarith only [hT]
  have h3 : 0 < T-3 := by linarith only [hT]
  have hp : 0 < T+1 := by linarith only [hT]
  have hid : 2*(T-3)*(T-1)*profileRatio 1 2 T =
      4*T-10-2*(T-3)/(T+1) := by
    unfold profileRatio
    rw [show T-1-2=T-3 by ring,show T-1+2=T+1 by ring]
    field_simp [h1.ne',h3.ne',hp.ne']
    ring
  have hloss : 0 < 2*(T-3)/(T+1) := by positivity
  have hstrong := DiskCovering.N23.Lower.Geometry.NormalizedRadialRoot.actual_ratio_lower ha
  change 4*T-10 < 2*(T-3)*(T-1)*
    radialRatio (radialT U a) (radialK U a) at hstrong
  apply (mul_lt_mul_iff_of_pos_left (show 0 < 2*(T-3)*(T-1) by positivity)).mp
  rw [hid]
  linarith only [hstrong,hloss]

theorem hasDerivAt_normal {a : ℝ} (ha : a ∈ Set.Ico 0 (maxArc U)) :
    HasDerivAt normal (normalFirst a) a := by
  have hU : U < 1/3 := by linarith only [DiskCovering.N23.Lower.Geometry.EarCurvature.upper_lt_quarter]
  exact Energy.SupportCapacity.ThirdRadius.hasDerivAt_capacity (kind:=.F) (Or.inl rfl) U_pos hU ha

theorem hasDerivAt_wide {a : ℝ} (ha : a ∈ Set.Ico 0 (maxArc U)) :
    HasDerivAt wide (wideFirst a) a := by
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1,ha.2.le⟩).2.2.1
  have h := (hasDerivAt_profile (by norm_num : (0 : ℝ) < 2)
    (show 2 < radialT U a-1 by linarith only [hT])).comp a
      (hasDerivAt_radialT U_pos.ne' (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ha))
  simpa only [wide_eq_profile,wideFirst,basicFirst,Energy.SupportCapacity.BasicKind.shift,Energy.SupportCapacity.BasicKind.span,
    Nat.cast_one,Nat.cast_ofNat] using h

theorem hasDerivAt_wideFirst {a : ℝ} (ha : a ∈ Set.Ico 0 (maxArc U)) :
    HasDerivAt wideFirst (wideSecond a) a := by
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1,ha.2.le⟩).2.2.1
  have h₁ := (hasDerivAt_profileFirst (by norm_num : (0 : ℝ) < 2)
    (show 2 < radialT U a-1 by linarith only [hT])).comp a
      (hasDerivAt_radialT U_pos.ne' (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ha))
  have h₂ := hasDerivAt_radialFirst U_pos.ne' (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ha)
  have hfirst : wideFirst = (profileFirst 1 2 ∘ radialT U) * radialFirst U := by
    funext x
    simp only [wideFirst,basicFirst,Energy.SupportCapacity.BasicKind.shift,Energy.SupportCapacity.BasicKind.span,
      Nat.cast_one,Nat.cast_ofNat,Pi.mul_apply,Function.comp_apply]
  have hsecond : wideSecond a =
      profileSecond 1 2 (radialT U a) * radialFirst U a * radialFirst U a +
      profileFirst 1 2 (radialT U a) * radialSecond U a := by
    simp only [wideSecond,basicSecond,Energy.SupportCapacity.BasicKind.shift,Energy.SupportCapacity.BasicKind.span,Nat.cast_one,Nat.cast_ofNat]
    ring
  rw [hfirst,hsecond]
  exact h₁.mul h₂

theorem hasDerivAt_port {a : ℝ} (ha : a ∈ Set.Ico 0 (maxArc U)) :
    HasDerivAt port (portFirst a) a :=
  ((hasDerivAt_wide ha).add (hasDerivAt_normal ha)).div_const 4

theorem wideSecond_neg {a : ℝ} (ha : a ∈ Set.Ioo 0 (maxArc U)) :
    wideSecond a < 0 := by
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1.le,ha.2.le⟩).2.2.1
  have hfirst := (DiskCovering.N23.Lower.Geometry.EarCurvature.radial_interior ha).2.2
  have hp := profileFirst_neg (by norm_num : (0 : ℝ) < 2)
    (show 2 < radialT U a-1 by linarith only [hT])
  have hid : wideSecond a = profileFirst 1 2 (radialT U a)*
      (radialRatio (radialT U a) (radialK U a)-
        profileRatio 1 2 (radialT U a))*(radialFirst U a)^2 := by
    unfold wideSecond basicSecond profileSecond
    rw [DiskCovering.N23.Lower.Geometry.EarCurvature.radialSecond_eq_ratio ha]
    norm_num [Energy.SupportCapacity.BasicKind.shift,Energy.SupportCapacity.BasicKind.span]
    ring
  rw [hid]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos hp (sub_pos.mpr (wide_ratio_lt ha)))
    (sq_pos_of_pos hfirst)

theorem continuousOn_wide : ContinuousOn wide (physicalDomain U) := by
  have hd : ∀ a ∈ physicalDomain U,radialT U a-1 ≠ 0 := by
    intro a ha
    linarith only [(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1]
  have hi : ContinuousOn (fun a => (2 : ℝ)/(radialT U a-1))
      (physicalDomain U) :=
    continuousOn_const.div
      ((continuous_radialT U).continuousOn.sub continuousOn_const) hd
  rw [wide_eq_profile]
  exact (Real.continuous_arcsin.comp_continuousOn hi).div_const Real.pi

theorem concaveOn_normal : ConcaveOn ℝ (physicalDomain U) normal := by
  have hU : U < 1/3 := by linarith only [DiskCovering.N23.Lower.Geometry.EarCurvature.upper_lt_quarter]
  exact Energy.SupportCapacity.ThirdRadius.concaveOn_capacity (kind:=.F) (Or.inl rfl) U_pos hU

theorem concaveOn_wide : ConcaveOn ℝ (physicalDomain U) wide := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (f':=wideFirst) (f'':=wideSecond)
    (convex_Icc _ _) continuousOn_wide
  · intro a ha
    have hi : a ∈ Set.Ioo 0 (maxArc U) := by
      simpa only [physicalDomain,interior_Icc] using ha
    exact (hasDerivAt_wide ⟨hi.1.le,hi.2⟩).hasDerivWithinAt
  · intro a ha
    have hi : a ∈ Set.Ioo 0 (maxArc U) := by
      simpa only [physicalDomain,interior_Icc] using ha
    exact (hasDerivAt_wideFirst ⟨hi.1.le,hi.2⟩).hasDerivWithinAt
  · intro a ha
    apply (wideSecond_neg ?_).le
    simpa only [physicalDomain,interior_Icc] using ha

theorem concaveOn_port : ConcaveOn ℝ (physicalDomain U) port := by
  refine ⟨convex_Icc _ _,?_⟩
  intro a ha b hb u v hu hv huv
  have hn := concaveOn_normal.2 ha hb hu hv huv
  have hw := concaveOn_wide.2 ha hb hu hv huv
  simp only [smul_eq_mul] at hn hw ⊢
  unfold port
  linarith only [hn,hw]

theorem normal_tangent {a₀ a : ℝ} (ha₀ : a₀ ∈ Set.Ico 0 (maxArc U))
    (ha : a ∈ physicalDomain U) :
    normal a ≤ normal a₀+normalFirst a₀*(a-a₀) :=
  Energy.Analytic.ConcaveSupportCertificate.le_tangent concaveOn_normal
    ⟨ha₀.1,ha₀.2.le⟩ ha (hasDerivAt_normal ha₀)

theorem port_tangent {a₀ a : ℝ} (ha₀ : a₀ ∈ Set.Ico 0 (maxArc U))
    (ha : a ∈ physicalDomain U) :
    port a ≤ port a₀+portFirst a₀*(a-a₀) :=
  Energy.Analytic.ConcaveSupportCertificate.le_tangent concaveOn_port
    ⟨ha₀.1,ha₀.2.le⟩ ha (hasDerivAt_port ha₀)

theorem port_midpoint {a b : ℝ} (ha : a ∈ physicalDomain U)
    (hb : b ∈ physicalDomain U) :
    port a+port b ≤ 2*port ((a+b)/2) := by
  have h := concaveOn_port.2 ha hb (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ)+(1/2 : ℝ)=1)
  have he : (1/2 : ℝ)*a+(1/2 : ℝ)*b=(a+b)/2 := by ring
  simp only [smul_eq_mul,he] at h
  linarith only [h]

end
end DiskCovering.N23.Lower.Geometry.SharedEarShadow
