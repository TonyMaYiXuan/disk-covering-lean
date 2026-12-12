module

public import DiskCovering.N24.Lower.B14.M23Edge
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea

@[expose] public section

namespace DiskCovering.N24.Lower.B14.M23Edge
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Basic (cross dot length length_sq sqNorm vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea DiskCovering.Geometry.Basic.VectorAngle

noncomputable section

/-- A true interior angle and its two actual adjoining rods bound the triangle
area at a fixed opposite chord, on the full acute and obtuse range. -/
theorem face_profile {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {i : Fin D.m} (f : IncidentFace D.center i) (hr : D.rho ≤ comparisonRadius) :
    let A := area f.val*scale^2
    let t := faceAngle f
    let v := oppositeLength f*scale/2
    0<t ∧ t<Real.pi ∧ v≤Real.sin t ∧ A≤Real.sin t*(1+Real.cos t) ∧
      A*(1-Real.cos t)≤v^2*Real.sin t := by
  dsimp only
  have gu := D.normalizedCover
  have hθ := angle_pos_lt_pi_of_cross_ne (face_cross_ne gu f)
  have hpU : 0<comparisonRadius := by norm_num [comparisonRadius,comparisonQ]
  have hsc : 0<scale := div_pos one_pos hpU
  have le1 : D.rho*scale≤1 := by
    unfold scale
    rw [one_div, ← div_eq_mul_inv]
    exact (div_le_one hpU).mpr hr
  have radius := radius_bound gu f
  have sθ : 0 ≤ Real.sin (faceAngle f) := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le
  have cθ := Real.neg_one_le_cos (faceAngle f)
  have hh := (area_at_site gu f).trans (one_triangle gu f)
  have h₁ : D.rho^2*scale^2 ≤ 1 := by
    nlinarith only [le1,mul_nonneg (sub_nonneg.mpr le1) (add_nonneg zero_le_one (mul_nonneg D.radius_nonneg hsc.le))]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg sθ (by linarith : 0≤1+Real.cos (faceAngle f)))
  refine ⟨hθ.1,hθ.2,?_,by nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg scale),h₂],?_⟩
  · rw [opposite_sine gu f]
    have fl := mul_le_mul_of_nonneg_right radius.2 hsc.le
    have L := mul_le_mul_of_nonneg_right (fl.trans le1) sθ
    linarith only [L]
  · let u := ray₀ f
    let v := ray₁ f
    let t := faceAngle f
    have ht : dot u v = length u * length v * Real.cos t := gram u v
    have e : (oppositeLength f)^2=(length u)^2+(length v)^2-2*dot u v := by
      simp only [oppositeLength,length_sq,u,v,ray₀,ray₁,sqNorm,vsub,dot]; ring
    have bound : 2*length u*length v*(1-Real.cos t) ≤ (oppositeLength f)^2 := by
      nlinarith only [e,ht,sq_nonneg (length u-length v)]
    have hcross : |cross u v|=length u*length v*Real.sin t := by
      by_cases h : 0≤cross u v
      · rw [abs_of_nonneg h]; exact cross_eq_of_nonneg h
      · rw [abs_of_neg (lt_of_not_ge h),cross_eq_of_nonpos (le_of_not_ge h),neg_neg]
        rfl
    have areaB := area_at_site gu f
    change area f.val ≤ |cross u v|/2 at areaB
    rw [hcross] at areaB
    have nu := mul_le_mul_of_nonneg_right areaB (sub_nonneg.mpr (Real.cos_le_one t))
    have st : 0 ≤ Real.sin t := sθ
    have k := mul_le_mul_of_nonneg_right bound st
    have uu : area f.val*(1-Real.cos t) ≤ (oppositeLength f)^2*Real.sin t/4 := by linarith only [nu,k]
    nlinarith only [mul_le_mul_of_nonneg_right uu (sq_nonneg scale)]

/-- Alternating upper polynomial for arctan(x)/x, proved by the derivative
on the whole nonnegative ray. Division by x is absent at the zero endpoint. -/
theorem atan_majorant {x : ℝ} (hx : 0≤x) :
    Real.arctan x ≤ x*(1-x^2/3+x^4/5-x^6/7+x^8/9) := by
  let p := fun y : ℝ => y-y^3/3+y^5/5-y^7/7+y^9/9-Real.arctan y
  have hd (y : ℝ) : HasDerivAt p (1-y^2+y^4-y^6+y^8-1/(1+y^2)) y := by
    have h := (((((hasDerivAt_id y).sub (((hasDerivAt_id y).pow 3).div_const 3)).add
      (((hasDerivAt_id y).pow 5).div_const 5)).sub (((hasDerivAt_id y).pow 7).div_const 7)).add
      (((hasDerivAt_id y).pow 9).div_const 9)).sub (Real.hasDerivAt_arctan y)
    convert h using 1 <;> first | rfl | (simp only [id_eq]; ring)
  have mono : Monotone p := monotone_of_hasDerivAt_nonneg hd (by
    intro y
    have key : 1-y^2+y^4-y^6+y^8-1/(1+y^2) = y^10/(1+y^2) := by
      field_simp [show 1+y^2≠0 by positivity]; ring
    change 0 ≤ 1-y^2+y^4-y^6+y^8-1/(1+y^2)
    rw [key]; positivity)
  have h := mono hx
  dsimp [p] at h
  rw [Real.arctan_zero] at h
  linarith

end
end DiskCovering.N24.Lower.B14.M23Edge
