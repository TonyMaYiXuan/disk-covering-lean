module

public import DiskCovering.N23.Lower.Geometry.SharedEarShadowConcavity

@[expose] public section

/-! Every intermediate short-ear shadow, not only its two endpoint
shadows, is concave in the original physical owner arc. Its radial
curvature ratio is bounded by the already proved wide-shadow ratio. -/
namespace DiskCovering.N23.Lower.Geometry.VariableShadow
open Root (U U_pos)

open Energy.SupportCapacity
noncomputable section

def value (c a : ℝ) : ℝ := profile 1 c (radialT U a)
def first (c a : ℝ) : ℝ := profileFirst 1 c (radialT U a)*radialFirst U a
def second (c a : ℝ) : ℝ :=
  profileSecond 1 c (radialT U a)*(radialFirst U a)^2+
    profileFirst 1 c (radialT U a)*radialSecond U a

theorem ratio_le_wide {c T : ℝ} (hc : c ∈ Set.Icc (1 : ℝ) 2) (hT : 3 < T) :
    profileRatio 1 c T ≤ profileRatio 1 2 T := by
  let L := T-1
  have hL : 2 < L := by dsimp only [L]; linarith only [hT]
  have hcm : 0 < L-c := by linarith only [hL,hc.2]
  have hcp : 0 < L+c := by linarith only [hL,hc.1]
  have h2m : 0 < L-2 := by linarith only [hL]
  have h2p : 0 < L+2 := by linarith only [hL]
  have hden : 0 < L^2-4 := by nlinarith only [hL]
  have hdenC : 0 < L^2-c^2 := by
    nlinarith only [mul_pos hcm hcp]
  have hc2 : c^2 ≤ 4 := by nlinarith only [hc.1,hc.2]
  have he (x : ℝ) (hm : L-x ≠ 0) (hp : L+x ≠ 0) (hd : L^2-x^2 ≠ 0) :
      1/(2*(L-x))+1/(2*(L+x)) = L/(L^2-x^2) := by
    field_simp [hm,hp,hd]
    ring
  have hd := div_le_div_of_nonneg_left (show 0 ≤ L by linarith only [hL]) hden
    (show L^2-4 ≤ L^2-c^2 by linarith only [hc2])
  unfold profileRatio
  change 1/L+1/(2*(L-c))+1/(2*(L+c)) ≤ 1/L+1/(2*(L-2))+1/(2*(L+2))
  rw [add_assoc,he c hcm.ne' hcp.ne' hdenC.ne',add_assoc,
    he 2 h2m.ne' h2p.ne' (by norm_num only [Nat.reducePow]; exact hden.ne')]
  norm_num only [show (2 : ℝ)^2 = 4 by norm_num]
  exact add_le_add_right hd (1/L)

theorem hasDerivAt_value {c a : ℝ} (hc : c ∈ Set.Icc (1 : ℝ) 2)
    (ha : a ∈ Set.Ico 0 (maxArc U)) : HasDerivAt (value c) (first c a) a := by
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1,ha.2.le⟩).2.2.1
  exact (hasDerivAt_profile (by linarith only [hc.1])
    (show c < radialT U a-1 by linarith only [hc.2,hT])).comp a
      (hasDerivAt_radialT U_pos.ne' (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ha))

theorem hasDerivAt_first {c a : ℝ} (hc : c ∈ Set.Icc (1 : ℝ) 2)
    (ha : a ∈ Set.Ico 0 (maxArc U)) : HasDerivAt (first c) (second c a) a := by
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1,ha.2.le⟩).2.2.1
  have h₁ := (hasDerivAt_profileFirst (by linarith only [hc.1])
    (show c < radialT U a-1 by linarith only [hc.2,hT])).comp a
      (hasDerivAt_radialT U_pos.ne' (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ha))
  have h₂ := hasDerivAt_radialFirst U_pos.ne' (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ha)
  convert h₁.mul h₂ using 1 <;>
    first | rfl | (simp only [Function.comp_apply]; unfold second; ring)

theorem second_neg {c a : ℝ} (hc : c ∈ Set.Icc (1 : ℝ) 2)
    (ha : a ∈ Set.Ioo 0 (maxArc U)) : second c a < 0 := by
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨ha.1.le,ha.2.le⟩).2.2.1
  have hp := profileFirst_neg (by linarith only [hc.1])
    (show c < radialT U a-1 by linarith only [hc.2,hT])
  have hr := (ratio_le_wide hc hT).trans_lt (DiskCovering.N23.Lower.Geometry.SharedEarShadow.wide_ratio_lt ha)
  have hid : second c a = profileFirst 1 c (radialT U a)*
      (radialRatio (radialT U a) (radialK U a)-profileRatio 1 c (radialT U a))*
        (radialFirst U a)^2 := by
    unfold second profileSecond
    rw [DiskCovering.N23.Lower.Geometry.EarCurvature.radialSecond_eq_ratio ha]
    ring
  rw [hid]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hp (sub_pos.mpr hr))
    (sq_pos_of_pos (DiskCovering.N23.Lower.Geometry.EarCurvature.radial_interior ha).2.2)

theorem concave {c : ℝ} (hc : c ∈ Set.Icc (1 : ℝ) 2) :
    ConcaveOn ℝ (physicalDomain U) (value c) := by
  have hcontinuous : ContinuousOn (value c) (physicalDomain U) := by
    have hd : ∀ a ∈ physicalDomain U,radialT U a-1 ≠ 0 := by
      intro a ha
      linarith only [(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1]
    exact (Real.continuous_arcsin.comp_continuousOn
      (continuousOn_const.div
        ((continuous_radialT U).continuousOn.sub continuousOn_const) hd)).div_const Real.pi
  apply concaveOn_of_hasDerivWithinAt2_nonpos (f':=first c) (f'':=second c)
    (convex_Icc _ _) hcontinuous
  · intro a ha
    have hi : a ∈ Set.Ioo 0 (maxArc U) := by simpa only [physicalDomain,interior_Icc] using ha
    exact (hasDerivAt_value hc ⟨hi.1.le,hi.2⟩).hasDerivWithinAt
  · intro a ha
    have hi : a ∈ Set.Ioo 0 (maxArc U) := by simpa only [physicalDomain,interior_Icc] using ha
    exact (hasDerivAt_first hc ⟨hi.1.le,hi.2⟩).hasDerivWithinAt
  · intro a ha
    apply (second_neg hc ?_).le
    simpa only [physicalDomain,interior_Icc] using ha

theorem tangent {c x a : ℝ} (hc : c ∈ Set.Icc (1 : ℝ) 2)
    (hx : x ∈ Set.Ico 0 (maxArc U)) (ha : a ∈ physicalDomain U) :
    value c a ≤ value c x+first c x*(a-x) :=
  Energy.Analytic.ConcaveSupportCertificate.le_tangent (concave hc) ⟨hx.1,hx.2.le⟩ ha (hasDerivAt_value hc hx)

theorem mono_span {c d a : ℝ} (ha : a ∈ physicalDomain U) (hcd : c ≤ d) :
    value c a ≤ value d a := by
  have hden : 0 ≤ radialT U a-1 := by
    linarith only [(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1]
  exact div_le_div_of_nonneg_right
    (Real.arcsin_le_arcsin (div_le_div_of_nonneg_right hcd hden)) Real.pi_pos.le

end
end DiskCovering.N23.Lower.Geometry.VariableShadow
