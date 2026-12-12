module

public import DiskCovering.N23.Lower.Geometry.RadialLogConvex
public import DiskCovering.N23.Lower.Geometry.CapEndpointGeometry
public import DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope
public import DiskCovering.N23.Lower.Geometry.EarChordDistance
public import DiskCovering.Geometry.Circle.CommonLens

@[expose] public section

/-! The two original internal owners of a three-step fan share both
their original circle switch and their original OOI witness. The first
and last unit anchors bound their direction separation. Unequal owner
arcs are retained through logarithmic radial convexity. -/
namespace DiskCovering.N23.Lower.Geometry.InternalOwnerLens
open Root (U U_pos gapCap)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqNorm vsub)

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
noncomputable section

theorem owner_chord_lower {a b lo hi : ℝ} {O₀ O₁ : Point}
    (ha : a ∈ physicalDomain U) (hb : b ∈ physicalDomain U)
    (hspan : hi-lo = a+b) (hlarge : (gapCap : ℝ) ≤ a+b)
    (hleft : sqDist (boundaryPoint lo) O₀ ≤ U^2)
    (hright : sqDist (boundaryPoint hi) O₁ ≤ U^2)
    (hrad₀ : U*radialT U a ≤ length O₀)
    (hrad₁ : U*radialT U b ≤ length O₁) :
    4*U^2*(radialT U ((a+b)/2))^2*(Real.sin (Real.pi*(a+b-(gapCap : ℝ))))^2 ≤
      sqDist O₀ O₁ := by
  have hg := DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap
  have hspan' : hi-lo ∈ Set.Icc (0 : ℝ) (1/6) := by
    rw [hspan]
    have hgnum : 2*(gapCap : ℝ) < 1/6 := by norm_num [gapCap]
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hg,hgnum]
  have hturn := DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.span_le_endpoint_views hspan' hleft hright
  have hfoot₀ := (DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.footprint_physical
    (boundaryPoint_sqNorm lo) hleft).2.trans hg
  have hfoot₁ := (DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.footprint_physical
    (boundaryPoint_sqNorm hi) hright).2.trans hg
  rw [hspan] at hturn
  have hsep : a+b-(gapCap : ℝ) ≤ viewShare O₀ O₁ := by
    linarith only [hturn,hfoot₀,hfoot₁]
  have hangle : Real.pi*viewShare O₀ O₁ = DiskCovering.Geometry.Basic.VectorAngle.angle O₀ O₁/2 := by
    unfold viewShare
    field_simp [Real.pi_ne_zero]
  have hs0 : 0 ≤ Real.sin (Real.pi*(a+b-(gapCap : ℝ))) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hlarge)
    · have h := mul_le_mul_of_nonneg_left hsep Real.pi_pos.le
      rw [hangle] at h
      linarith only [h,(DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc O₀ O₁).2,Real.pi_pos]
  have hsin : Real.sin (Real.pi*(a+b-(gapCap : ℝ))) ≤
      Real.sin (DiskCovering.Geometry.Basic.VectorAngle.angle O₀ O₁/2) := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · nlinarith only [Real.pi_pos,hlarge]
    · linarith only [(DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc O₀ O₁).2]
    · have h := mul_le_mul_of_nonneg_left hsep Real.pi_pos.le
      rwa [hangle] at h
  have hs1 : 0 ≤ Real.sin (DiskCovering.Geometry.Basic.VectorAngle.angle O₀ O₁/2) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · linarith only [(DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc O₀ O₁).1]
    · linarith only [(DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc O₀ O₁).2,Real.pi_pos]
  have hsqsin := (sq_le_sq₀ hs0 hs1).mpr hsin
  have hT₀ := DiskCovering.N23.Lower.Geometry.RadialLogConvex.radius_pos ha
  have hT₁ := DiskCovering.N23.Lower.Geometry.RadialLogConvex.radius_pos hb
  have hprod := mul_le_mul hrad₀ hrad₁ (mul_nonneg U_pos.le hT₁.le) (length_nonneg O₀)
  have hmid := mul_le_mul_of_nonneg_left (DiskCovering.N23.Lower.Geometry.RadialLogConvex.midpoint_squared ha hb)
    (sq_nonneg U)
  have hrad : U^2*(radialT U ((a+b)/2))^2 ≤ length O₀*length O₁ := by
    nlinarith only [hprod,hmid]
  have hradmul := mul_le_mul_of_nonneg_right hrad
    (sq_nonneg (Real.sin (Real.pi*(a+b-(gapCap : ℝ)))))
  have hsinmul := mul_le_mul_of_nonneg_left hsqsin
    (mul_nonneg (length_nonneg O₀) (length_nonneg O₁))
  have hdouble := Real.cos_two_mul (DiskCovering.Geometry.Basic.VectorAngle.angle O₀ O₁/2)
  rw [show 2*(DiskCovering.Geometry.Basic.VectorAngle.angle O₀ O₁/2) = DiskCovering.Geometry.Basic.VectorAngle.angle O₀ O₁ by ring] at hdouble
  have hcircle := Real.sin_sq_add_cos_sq (DiskCovering.Geometry.Basic.VectorAngle.angle O₀ O₁/2)
  have hcos : Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle O₀ O₁) =
      1-2*(Real.sin (DiskCovering.Geometry.Basic.VectorAngle.angle O₀ O₁/2))^2 := by
    nlinarith only [hdouble,hcircle]
  have hd := DiskCovering.N23.Lower.Geometry.EarChordDistance.chord_square O₀ O₁
  rw [hcos] at hd
  have hlength : (edgeLength O₀ O₁)^2 = sqDist O₀ O₁ := length_sq _
  nlinarith only [hd,hlength,hradmul,hsinmul,sq_nonneg (length O₀-length O₁)]

theorem shallow_radius_lower {a b lo hi : ℝ} {O₀ O₁ Q W S : Point}
    (ha : a ∈ physicalDomain U) (hb : b ∈ physicalDomain U)
    (hspan : hi-lo = a+b) (hlarge : (gapCap : ℝ) ≤ a+b)
    (hleft : sqDist (boundaryPoint lo) O₀ ≤ U^2)
    (hright : sqDist (boundaryPoint hi) O₁ ≤ U^2)
    (hrad₀ : U*radialT U a ≤ length O₀)
    (hrad₁ : U*radialT U b ≤ length O₁)
    (hQ : sqNorm Q = 1)
    (hQ₀ : sqDist Q O₀ ≤ U^2) (hQ₁ : sqDist Q O₁ ≤ U^2)
    (hW₀ : sqDist W O₀ ≤ U^2) (hW₁ : sqDist W O₁ ≤ U^2)
    (hWS : sqDist W S ≤ U^2) :
    0 ≤ 1-(radialT U ((a+b)/2)*Real.sin (Real.pi*(a+b-(gapCap : ℝ))))^2 ∧
      1/U-1-2*Real.sqrt
        (1-(radialT U ((a+b)/2)*Real.sin (Real.pi*(a+b-(gapCap : ℝ))))^2) ≤
        length S/U := by
  let t := radialT U ((a+b)/2)*Real.sin (Real.pi*(a+b-(gapCap : ℝ)))
  have hchord := owner_chord_lower ha hb hspan hlarge hleft hright hrad₀ hrad₁
  have hlens := DiskCovering.Geometry.Circle.CommonLens.joint_sq hQ₀ hQ₁ hW₀ hW₁
  have hchord' : 4*U^2*t^2 ≤ sqDist O₀ O₁ := by
    dsimp only [t]
    nlinarith only [hchord]
  have hrad : 0 ≤ 1-t^2 := by
    have hdist0 : 0 ≤ sqDist Q W := by unfold sqDist; positivity
    have hprod : 0 ≤ U^2*(1-t^2) := by
      nlinarith only [hchord',hlens,hdist0]
    by_contra hn
    have hneg := mul_neg_of_pos_of_neg (sq_pos_of_pos U_pos) (lt_of_not_ge hn)
    linarith only [hprod,hneg]
  have hsqrt := Real.sq_sqrt hrad
  have hdist : length (vsub Q W) ≤ 2*U*Real.sqrt (1-t^2) := by
    apply length_le_of_sq_le (mul_nonneg (mul_nonneg (by norm_num) U_pos.le) (Real.sqrt_nonneg _))
    change sqDist Q W ≤ _
    have hidentity : (2*U*Real.sqrt (1-t^2))^2 = 4*U^2*(1-t^2) := by
      rw [mul_pow,mul_pow,hsqrt]
      ring
    rw [hidentity]
    nlinarith only [hchord',hlens]
  have hWS' := length_le_of_sq_le U_pos.le (show sqNorm (vsub W S) ≤ U^2 from hWS)
  have htriangle := length_vsub_triangle Q W S
  have horigin := length_vsub_triangle Q S (0,0)
  have hQlen : length Q = 1 := by simp only [length,hQ,Real.sqrt_one]
  rw [show vsub S (0,0) = S by simp [vsub],
    show vsub Q (0,0) = Q by simp [vsub], hQlen] at horigin
  refine ⟨hrad, ?_⟩
  change 1/U-1-2*Real.sqrt (1-t^2) ≤ length S/U
  apply (le_div_iff₀ U_pos).mpr
  have he : (1/U-1-2*Real.sqrt (1-t^2))*U = 1-U-2*U*Real.sqrt (1-t^2) := by
    field_simp [U_pos.ne']
  rw [he]
  linarith only [hdist,hWS',htriangle,horigin]

end
end DiskCovering.N23.Lower.Geometry.InternalOwnerLens
