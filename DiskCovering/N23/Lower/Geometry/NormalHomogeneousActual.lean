module

public import DiskCovering.N23.Lower.Geometry.NormalHomogeneousBound
public import DiskCovering.N23.Lower.Geometry.NormalFanPhase

@[expose] public section

/-! The homogeneous angle estimate is applied to the same endpoint and
the same chord phase as the original normal face. No independent radial
or angular variable is substituted for a physical point. -/
namespace DiskCovering.N23.Lower.Geometry.NormalHomogeneous
open Root (U U_pos)
open DiskCovering.Geometry.Basic (length)

open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.N23.Lower.Geometry.SharedEarShadow
noncomputable section

theorem actual_normal {A B : Point} {a p q y : ℝ}
    (ha : a ∈ physicalDomain U) (hp : p ∈ Set.Icc (0 : ℝ) (1/2))
    (hA : U < length A) (hE : viewShare A B ≤ E U a p)
    (hphase : Real.sin (Real.pi*p) = edgeLength A B/(2*U))
    (hq : q ∈ Set.Ioo (0 : ℝ) (Real.pi/2))
    (hy : y ∈ Set.Ioo (0 : ℝ) (Real.pi/2))
    (hcontact : 2*Real.sin q*Real.sin y ≤ Real.sin (Real.pi/3)) :
    viewShare A B ≤ beta q y*(Real.arcsin (U/length A)/Real.pi)+gamma q y*p := by
  have hAp : 0 < length A := U_pos.trans hA
  have hratio : U/length A ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(div_pos U_pos hAp).le,(div_le_one hAp).mpr hA.le⟩
  have ht : Real.arcsin (U/length A) ∈ halfDomain :=
    ⟨by simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hratio.1,
      Real.arcsin_le_pi_div_two _⟩
  have hv : Real.pi*p ∈ halfDomain := by
    constructor <;> nlinarith only [hp.1,hp.2,Real.pi_pos]
  have hview : viewShare A B ∈ Set.Icc (0 : ℝ) (1/6) :=
    ⟨div_nonneg (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc A B).1 (by positivity),
      hE.trans (DiskCovering.N23.Lower.Geometry.AdjacentCapLensPrice.normal_le_sixth ha hp)⟩
  have hw : Real.pi*viewShare A B ∈ Set.Icc (0 : ℝ) (Real.pi/6) := by
    constructor <;> nlinarith only [hview.1,hview.2,Real.pi_pos]
  have hproj := DiskCovering.N23.Lower.Geometry.NormalFanPhase.endpoint_projection A B
  have hangle : 2*(Real.pi*viewShare A B) = DiskCovering.Geometry.Basic.VectorAngle.angle A B := by
    unfold viewShare
    field_simp [Real.pi_ne_zero]
  have hs : Real.sin (2*(Real.pi*viewShare A B)) ≤
      2*Real.sin (Real.arcsin (U/length A))*Real.sin (Real.pi*p) := by
    rw [hangle,Real.sin_arcsin (by linarith only [hratio.1]) hratio.2,hphase]
    have he : 2*(U/length A)*(edgeLength A B/(2*U)) = edgeLength A B/length A := by
      field_simp [U_pos.ne',hAp.ne']
    rw [he]
    exact (le_div_iff₀ hAp).mpr (by nlinarith only [hproj])
  have h := homogeneous_below_threshold hq hy hcontact ht hv hw hs
  apply (mul_le_mul_iff_of_pos_left Real.pi_pos).mp
  convert h using 1
  field_simp [Real.pi_ne_zero]

theorem mixed_normal_net {v a p x β γ η e μ B : ℝ}
    (ha : a ∈ physicalDomain U) (hp : p ∈ Set.Icc (0 : ℝ) (1/2))
    (he : e ∈ Set.Icc (0 : ℝ) (3/10)) (hμ : μ ∈ Set.Icc (0 : ℝ) 1)
    (hx : 0 ≤ x) (hβ : β ≤ B) (hbalance : (1-μ)*e+μ*γ ≤ η)
    (hE : v ≤ E U a p) (hradial : v ≤ β*x+γ*p) :
    v-η*p ≤ (1-μ)*pricedEnvelope .E U e a+μ*B*x := by
  have hmax := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E ha he hp
  have hnet : v-e*p ≤ pricedEnvelope .E U e a := by linarith only [hE,hmax]
  have h₀ := mul_le_mul_of_nonneg_left hnet (sub_nonneg.mpr hμ.2)
  have h₁ := mul_le_mul_of_nonneg_left hradial hμ.1
  have h₂ := mul_le_mul_of_nonneg_right hβ hx
  have h₃ := mul_le_mul_of_nonneg_left h₂ hμ.1
  have h₄ := mul_le_mul_of_nonneg_right hbalance hp.1
  nlinarith only [h₀,h₁,h₃,h₄]

end
end DiskCovering.N23.Lower.Geometry.NormalHomogeneous
