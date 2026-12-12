module

public import DiskCovering.N30.Lower.B16.OneDeep.Transfer
public import DiskCovering.N30.Lower.B15.OneDeep.Probe

@[expose] public section

namespace DiskCovering.N30.Lower.B16.OneDeep
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (dot_le_length_mul length length_nonneg length_sq sqNorm)
open DiskCovering.N30.Lower.Classification Classification.TwoFanFootprints Classification.TwoFanAttached
open DiskCovering.Geometry.Wheel.WheelTriangleGeometry DiskCovering.Geometry.Circle.ArcOwnerRadius DiskCovering.Geometry.UnitDiskVoronoi
open scoped Classical
noncomputable section

private theorem endpoint_product {e c : Point} {r a : ℝ} (unit : sqNorm e=1)
    (pos : 0≤Real.cos a) (plus : sqDist (arcPlus e a) c≤r^2)
    (minus : sqDist (arcMinus e a) c≤r^2) :
    1+(length c)^2-r^2≤2*length c*Real.cos a := by
  let C:=frame e c
  rw [←frame_sqDist unit,frame_arcPlus unit] at plus
  rw [←frame_sqDist unit,frame_arcMinus unit] at minus
  change (Real.cos a-C.1)^2+(Real.sin a-C.2)^2≤r^2 at plus
  change (Real.cos a-C.1)^2+(-Real.sin a-C.2)^2≤r^2 at minus
  have norm : C.1^2+C.2^2=(length c)^2 := (frame_sqNorm unit c).trans (length_sq c).symm
  have proj := dot_le_length_mul c e
  rw [show length e=1 by simp [length,unit],mul_one] at proj
  change C.1≤length c at proj
  nlinarith only [plus,minus,norm,Real.cos_sq_add_sin_sq a,mul_le_mul_of_nonneg_right proj pos]

theorem owner_product {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (o : Fin D.B) :
    1+(length (D.center (D.boundary.owner o)))^2-D.rho^2≤
      2*length (D.center (D.boundary.owner o))*Real.cos (D.halfArc o) := by
  let lo:=D.boundary.turns o.castSucc
  let hi:=D.boundary.turns o.succ
  apply endpoint_product (midpointDirection_sqNorm lo hi)
  · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [D.halfArc_pos o,Real.pi_pos],
      by linarith [D.halfArc_lt_pi_div_six o,Real.pi_pos]⟩
  · change sqDist (arcPlus (midpointDirection lo hi) (Real.pi*(hi-lo))) _≤_
    rw [arcPlus_midpoint]
    exact (D.anchor_rods o).2
  · change sqDist (arcMinus (midpointDirection lo hi) (Real.pi*(hi-lo))) _≤_
    rw [arcMinus_midpoint]
    exact (D.anchor_rods o).1

theorem quadratic_cos {a : ℝ} (lo : 0≤a) (hi : a≤0.22) :
    Real.cos a≤1-0.4979*a^2 := by
  have h:=Real.sin_ge_sub_cube (show 0≤a/2 by linarith)
  have sq:=pow_le_pow_left₀ lo hi 2
  have hs : 0.99798*(a/2)≤Real.sin (a/2) := by
    nlinarith only [h,lo,mul_le_mul_of_nonneg_right sq lo]
  have ht:=pow_le_pow_left₀ (show 0≤0.99798*(a/2) by linarith) hs 2
  have id:=Real.cos_two_mul_eq_one_sub (a/2)
  rw [show 2*(a/2)=a by ring] at id
  nlinarith only [ht,id,sq_nonneg a]

/-- An outward-rounded scalar radial bound pays the actual owner's half-arc. -/
theorem radial_cap {ρ : ℝ} (M : StrictModel ρ) (o : Fin M.diagram.B) {H a : ℝ}
    (hH : 45820*length (M.diagram.center (M.diagram.boundary.owner o))≤H)
    (cut : H≤44500) (lo : 0≤a) (hi : a≤0.219806)
    (paid : 9991^2 < (45820-H)^2+0.9958*45820*H*a^2) : M.diagram.halfArc o≤a := by
  let D:=M.diagram
  let s:=45820*length (D.center (D.boundary.owner o))
  have spos : 0≤s:=mul_nonneg (by norm_num) (length_nonneg _)
  have sH : s≤H:=hH
  by_contra! lt
  have hc:Real.cos (D.halfArc o)≤Real.cos a:=Real.cos_le_cos_of_nonneg_of_le_pi lo
    (by linarith [D.halfArc_lt_pi_div_six o,Real.pi_pos]) lt.le
  have cos:=hc.trans (quadratic_cos lo (by linarith only [hi]))
  have hh:=owner_product D o
  have scale := mul_le_mul_of_nonneg_left hh (sq_nonneg (45820:ℝ))
  have r:=pow_le_pow_left₀ (mul_nonneg (by norm_num) D.radius_nonneg) (scaled_radius M) 2
  have ball : (45820-s)^2 + 0.9958*45820*s*a^2≤9991^2 := by
    have hcos:=mul_le_mul_of_nonneg_left cos spos
    dsimp only [s] at hcos ⊢
    nlinarith only [scale,r,hcos]
  have a2:=pow_le_pow_left₀ lo hi 2
  have non : 0≤2*45820*(1-0.4979*a^2)-(s+H) := by linarith only [a2,cut,sH]
  have mono:=mul_nonneg (sub_nonneg.mpr sH) non
  nlinarith only [paid,ball,mono]

end
end DiskCovering.N30.Lower.B16.OneDeep
