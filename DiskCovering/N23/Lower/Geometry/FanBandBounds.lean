module

public import DiskCovering.N23.Lower.Geometry.InternalOwnerLens
public import DiskCovering.N23.Lower.Geometry.TwoAnchorRadialProfile

@[expose] public section

/-! Fixed radial bands imply full-span and internal-span bounds for the
same three-step fan. Only the band endpoint comparisons are finite gates;
their monotonic transport is proved on the complete physical interval. -/
namespace DiskCovering.N23.Lower.Geometry.FanBandBounds
open Root (U U_pos gapCap)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
noncomputable section

def internalBarrier (σ : ℝ) : ℝ :=
  1/U-1-2*Real.sqrt (1-(radialT U (σ/2)*Real.sin (Real.pi*(σ-(gapCap : ℝ))))^2)

theorem span_lt_of_radius_gate {S : Point} {δ d s : ℝ}
    (hquad : 1+(length S)^2-2*length S*Real.cos (Real.pi*δ) ≤ (3*U)^2)
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1/2)) (hd : 0 ≤ d)
    (hS : 0 < length S) (hs : length S ≤ U*s)
    (hmono : (U*s)^2 ≤ 1-9*U^2)
    (hgate : 2*(U*s)*Real.cos (Real.pi*d) < 1+(U*s)^2-9*U^2) :
    δ < d := by
  by_contra hnot
  have hle : d ≤ δ := le_of_not_gt hnot
  have hcos : Real.cos (Real.pi*δ) ≤ Real.cos (Real.pi*d) := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · exact mul_nonneg Real.pi_pos.le hd
    · nlinarith only [Real.pi_pos,hδ.2]
    · exact mul_le_mul_of_nonneg_left hle Real.pi_pos.le
  have hu : 0 < U*s := hS.trans_le hs
  have hsc : length S*(U*s) ≤ (U*s)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hs hu.le]
  have hproduct := mul_nonneg (sub_nonneg.mpr hs)
    (show 0 ≤ 1-9*U^2-(U*s)*length S by nlinarith only [hsc,hmono])
  have hqc := mul_le_mul_of_nonneg_left hcos (show 0 ≤ 2*length S by positivity)
  have hactual : 1+(length S)^2-9*U^2 ≤
      2*length S*Real.cos (Real.pi*d) := by nlinarith only [hquad,hqc]
  have ha := mul_le_mul_of_nonneg_left hactual hu.le
  have hg := mul_lt_mul_of_pos_left hgate hS
  nlinarith only [ha,hg,hproduct]

theorem span_lt_of_sine_gate {S : Point} {δ d : ℝ}
    (hquad : 1+(length S)^2-2*length S*Real.cos (Real.pi*δ) ≤ (3*U)^2)
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1/2)) (hd : 0 ≤ d)
    (hgate : 3*U < Real.sin (Real.pi*d)) : δ < d := by
  by_contra hnot
  have hle : d ≤ δ := le_of_not_gt hnot
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by nlinarith only [Real.pi_pos,hd]) (by nlinarith only [Real.pi_pos,hδ.2])
    (mul_le_mul_of_nonneg_left hle Real.pi_pos.le)
  have hc := DiskCovering.N23.Lower.Geometry.TwoAnchorRadialProfile.sin_span_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) U_pos.le) hδ hquad
  linarith only [hgate,hs,hc]

theorem internal_monotone {j σ : ℝ}
    (hj : j/2 ∈ physicalDomain U) (hσ : σ/2 ∈ physicalDomain U)
    (hl : (gapCap : ℝ) ≤ j) (hle : j ≤ σ) :
    internalBarrier j ≤ internalBarrier σ := by
  have hg := DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap
  have hT := DiskCovering.N23.Lower.Geometry.RadialLogConvex.radial_monotone hj hσ (by linarith only [hle])
  have hs0 : 0 ≤ Real.sin (Real.pi*(j-(gapCap : ℝ))) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hl)
    · have hnum : (gapCap : ℝ) ≤ 1 := by norm_num [gapCap]
      nlinarith only [hj.2,hg,hnum,Real.pi_pos]
  have hs1 : 0 ≤ Real.sin (Real.pi*(σ-(gapCap : ℝ))) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · nlinarith only [Real.pi_pos,hl,hle]
    · have hnum : (gapCap : ℝ) ≤ 1 := by norm_num [gapCap]
      nlinarith only [hσ.2,hg,hnum,Real.pi_pos]
  have hsin : Real.sin (Real.pi*(j-(gapCap : ℝ))) ≤
      Real.sin (Real.pi*(σ-(gapCap : ℝ))) := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · nlinarith only [Real.pi_pos,hl]
    · have hnum : (gapCap : ℝ) ≤ 1/2 := by norm_num [gapCap]
      nlinarith only [hσ.2,hg,hnum,Real.pi_pos]
    · nlinarith only [Real.pi_pos,hle]
  have hprod := mul_le_mul hT hsin hs0 (DiskCovering.N23.Lower.Geometry.RadialLogConvex.radius_pos hσ).le
  have hjprod := mul_nonneg (DiskCovering.N23.Lower.Geometry.RadialLogConvex.radius_pos hj).le hs0
  have hσprod := mul_nonneg (DiskCovering.N23.Lower.Geometry.RadialLogConvex.radius_pos hσ).le hs1
  have hsq := (sq_le_sq₀ hjprod hσprod).mpr hprod
  have hroot := Real.sqrt_le_sqrt (sub_le_sub_left hsq 1)
  unfold internalBarrier
  linarith only [hroot]

theorem internal_lt_of_gate {σ j s : ℝ}
    (hσ : σ/2 ∈ physicalDomain U) (hj : j/2 ∈ physicalDomain U)
    (hjg : (gapCap : ℝ) ≤ j)
    (hlens : (gapCap : ℝ) ≤ σ → internalBarrier σ ≤ s)
    (hgate : s < internalBarrier j) : σ < j := by
  by_contra hnot
  have hle : j ≤ σ := le_of_not_gt hnot
  have hm := internal_monotone hj hσ hjg hle
  have hl := hlens (hjg.trans hle)
  linarith only [hm,hl,hgate]

end
end DiskCovering.N23.Lower.Geometry.FanBandBounds
