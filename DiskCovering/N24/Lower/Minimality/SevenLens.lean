module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
public import DiskCovering.Geometry.Basic.SignedAngle
public import DiskCovering.Energy.Analytic.CircleAnchorArea

@[expose] public section

namespace DiskCovering.N24.Lower.Minimality.SevenLens
open Geometry.Basic (length length_nonneg length_sq length_vsub_triangle vsub)
open Energy.SupportCapacity.SupportCapacityGeometry Geometry.Basic.SignedAngle Geometry.Wheel.WheelTriangleGeometry
noncomputable section

/-- Moving a nonnegative squared amount from the smaller length to the larger
cannot increase their sum. The statement allows a strict disk slack. -/
theorem transfer {l k a b v : ℝ} (hl : 0≤l) (hk : 0≤k) (ha : 0≤a) (hb : 0≤b)
    (hv : 0≤v) (hab : b≤a) (h₁ : l^2=a^2+v) (h₂ : k^2+v≤b^2) : l+k≤a+b := by
  have hdiff := mul_nonneg (sub_nonneg.mpr hab) (add_nonneg ha hb)
  have hdiff' : 0≤a^2-b^2 := by nlinarith only [hdiff]
  have hmul := mul_le_mul_of_nonneg_left (show k^2≤b^2-v by linarith) (sq_nonneg l)
  rw [h₁] at hmul
  have hh : (l*k)^2≤(a*b)^2 := by
    nlinarith only [hmul,mul_nonneg hv hdiff',sq_nonneg v,h₁]
  have hp := (sq_le_sq₀ (mul_nonneg hl hk) (mul_nonneg ha hb)).mp hh
  apply (sq_le_sq₀ (add_nonneg hl hk) (add_nonneg ha hb)).mp
  nlinarith only [h₁,h₂,hp]

/-- The two actual shell endpoints are in the same witness disk. Their geometric
mean controls the maximum possible witness radius for their actual angular gap.
All lengths use the original physical witness radius `r` as a common scale. -/
theorem geometric_mean_lens {w p q : Point} {r u : ℝ} (hr : 0<r)
    (hp : sqDist w p≤r^2) (hq : sqDist w q≤r^2)
    (hδ : Geometry.Basic.SignedAngle.value p q = 2*u) (hc : 0≤Real.cos u)
    (hminp : r ≤ length p) (hminq : r ≤ length q) :
    let z := Real.sqrt ((length p/r)*(length q/r))
    0≤1-(z*Real.sin u)^2 ∧
    length w/r ≤ z*Real.cos u+Real.sqrt (1-(z*Real.sin u)^2) := by
  let x := length p/r
  let y := length q/r
  let z := Real.sqrt (x*y)
  let l := length (edgeMidpoint p q)/r
  let e := (edgeLength p q/2)/r
  let k := length (vsub w (edgeMidpoint p q))/r
  let v := (x-y)^2/4
  have hx : 1≤x := (le_div_iff₀ hr).mpr (by simpa using hminp)
  have hy : 1≤y := (le_div_iff₀ hr).mpr (by simpa using hminq)
  have hz₁ : 1≤x*y := by nlinarith only [hx,hy,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  have hz : z^2=x*y := Real.sq_sqrt (by linarith)
  have hv : 0≤v := by dsimp [v]; positivity
  have hplus : x^2+y^2=2*(l^2+e^2) := by
    dsimp [x,y,l,e]; field_simp [hr.ne']; nlinarith only [midpoint_parallelogram p q]
  have hminus : l^2-e^2=x*y*Real.cos (2*u) := by
    dsimp [x,y,l,e]; field_simp [hr.ne']
    have h₁ := midpoint_dot p q
    have h₂ := Geometry.Basic.SignedAngle.gram_value p q
    rw [hδ] at h₂
    nlinarith only [h₁,h₂]
  have ht := Real.cos_two_mul u
  have hs := Real.sin_sq_add_cos_sq u
  have hcomp : Real.cos (2*u) = (Real.cos u)^2-(Real.sin u)^2 := by nlinarith only [ht,hs]
  rw [hcomp,←hz] at hminus
  have htrig : z^2 = z^2*((Real.sin u)^2+(Real.cos u)^2) := by rw [hs,mul_one]
  have hfirst : l^2=(z*Real.cos u)^2+v := by
    dsimp [v]; nlinarith only [hplus,hminus,htrig,hz]
  have hsecond : e^2=(z*Real.sin u)^2+v := by
    dsimp [v]; nlinarith only [hplus,hminus,htrig,hz]
  have hlens : k^2+e^2≤1 := by
    dsimp [k,e]; rw [div_pow,div_pow,← add_div,div_le_one (sq_pos_of_pos hr),length_sq]
    exact midpoint_lens_square hp hq
  have rad : 0≤1-(z*Real.sin u)^2 := by nlinarith only [sq_nonneg k,hlens,hsecond,hv]
  let b := Real.sqrt (1-(z*Real.sin u)^2)
  have hbsq : b^2=1-(z*Real.sin u)^2 := Real.sq_sqrt rad
  have hbp : 0≤b := Real.sqrt_nonneg _
  have hzp : 0≤z := Real.sqrt_nonneg _
  have cpos := mul_nonneg hzp hc
  have cmp : b≤z*Real.cos u := (sq_le_sq₀ hbp cpos).mp (by nlinarith only [hbsq,htrig,hz,hz₁])
  have hl : 0≤l := div_nonneg (length_nonneg _) hr.le
  have hk : 0≤k := div_nonneg (length_nonneg _) hr.le
  have htransfer := transfer hl hk cpos hbp hv cmp hfirst (by nlinarith only [hbsq,hsecond,hlens])
  have htri := length_vsub_triangle w (edgeMidpoint p q) (0,0)
  simp only [vsub,sub_zero] at htri
  have hnorm := div_le_div_of_nonneg_right htri hr.le
  change 0≤1-(z*Real.sin u)^2 ∧ length w/r≤z*Real.cos u+b
  refine ⟨rad,?_⟩
  dsimp only [l,k] at htransfer
  rw [add_div] at hnorm
  change length w / r ≤
    length (vsub w (edgeMidpoint p q)) / r + length (edgeMidpoint p q) / r at hnorm
  exact hnorm.trans (by simpa only [add_comm] using htransfer)

/-- Reverse the quadratic inequality only on the side of its actual lower root.
This permits interval certificates to use a lower witness radius throughout. -/
theorem lower_root {z w c s : ℝ} (hw : 0≤w) (hz : 0≤z) (hc : 0≤c)
    (hcircle : s^2+c^2=1) (hrad : 0≤1-(z*s)^2)
    (h : w≤z*c+Real.sqrt (1-(z*s)^2)) :
    0≤1-(w*s)^2 ∧ w*c-Real.sqrt (1-(w*s)^2)≤z := by
  let b := Real.sqrt (1-(z*s)^2)
  have hb : b^2=1-(z*s)^2 := Real.sq_sqrt hrad
  have hbp : 0≤b := Real.sqrt_nonneg _
  have hc₁ : c≤1 := by nlinarith [sq_nonneg s]
  by_cases hside : z*c ≤ w
  · have hu : w-z*c≤b := by dsimp [b]; linarith
    have hp := (sq_le_sq₀ (sub_nonneg.mpr hside) hbp).mpr hu
    have h₁ : w^2*(s^2+c^2)=w^2 := by rw [hcircle,mul_one]
    have h₂ : z^2*(s^2+c^2)=z^2 := by rw [hcircle,mul_one]
    have hsquare : (z-w*c)^2≤1-(w*s)^2 := by nlinarith only [hp,hb,h₁,h₂]
    have hr' : 0≤1-(w*s)^2 := (sq_nonneg _).trans hsquare
    refine ⟨hr',?_⟩
    have he := (sq_le_sq₀ (abs_nonneg (z-w*c)) (Real.sqrt_nonneg _)).mp
      (show |z-w*c|^2 ≤ (Real.sqrt (1-(w*s)^2))^2 by rw [sq_abs,Real.sq_sqrt hr']; exact hsquare)
    linarith only [(abs_le.mp he).1]
  · have hz' : z*c≤z := by nlinarith only [mul_nonneg hz (sub_nonneg.mpr hc₁)]
    have hwz : w≤z := (le_of_not_ge hside).trans hz'
    have he := (sq_le_sq₀ hw hz).mpr hwz
    have hws : (w*s)^2≤(z*s)^2 := by nlinarith only [mul_le_mul_of_nonneg_right he (sq_nonneg s)]
    exact ⟨by linarith, by nlinarith only [hwz,mul_nonneg hw (sub_nonneg.mpr hc₁),Real.sqrt_nonneg (1-(w*s)^2)]⟩

end
end DiskCovering.N24.Lower.Minimality.SevenLens
