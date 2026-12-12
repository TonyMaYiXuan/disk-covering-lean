module

public import DiskCovering.N26.Lower.Minimality.EndpointPrices
public import DiskCovering.N26.Lower.Minimality.RimFaces

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open Geometry.Basic (cross dot length length_sq sqNorm vsub)

open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.UnitDiskVoronoi.VoronoiStarArea Geometry.Basic.VectorAngle
noncomputable section

abbrev basePrice : ℝ := 24224/100000
abbrev constantPrice : ℝ := 11263/10000
private def areaSlope (x : ℝ) := Real.sin x/(4*(1-Real.cos x))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem end_sine_check : Exact.Interval.RationalTrig.checkSinRadian (5/2) 0 (3/5) = true := by
  decide +kernel

private theorem scalar_apex_price {x z D : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) Real.pi)
    (hz : 0 ≤ z) (hzmax : z ≤ 4*(Real.sin x)^2) (hD : D ≤ areaSlope x*z) :
    D+x/2 ≤ max (constantPrice+basePrice*z) (Real.pi/2) := by
  let k := areaSlope x
  change D ≤ k*z at hD
  have hsin := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hcos : Real.cos x < 1 := by
    simpa only [Real.cos_zero] using Real.strictAntiOn_cos
      ⟨(le_rfl : (0:ℝ) ≤ 0),Real.pi_pos.le⟩ ⟨hx.1.le,hx.2.le⟩ hx.1
  have hc : 0 < 1-Real.cos x := by linarith
  have hkey : k*(4*(Real.sin x)^2)=Real.sin x*(1+Real.cos x) := by
    dsimp [k,areaSlope]
    field_simp [hc.ne']
    nlinarith only [Real.sin_sq_add_cos_sq x]
  let cut := (Real.pi/2-constantPrice)/basePrice
  have hcut : basePrice*cut+constantPrice=Real.pi/2 := by dsimp [cut]; ring
  have hc0 : 0 ≤ cut := by dsimp [cut,basePrice,constantPrice]; linarith [Real.pi_gt_three]
  have hc2 : cut ≤ 2 := by dsimp [cut,basePrice,constantPrice]; linarith [Real.pi_lt_d20]
  have hcl : (36:ℝ)/25 < cut := by dsimp [cut,basePrice,constantPrice]; linarith [Real.pi_gt_d20]
  have hob (ha : Real.pi/2 ≤ x) : k ≤ (Real.pi-x)/4 := by
    have hcos' : Real.cos x ≤ 0 := by
      simpa only [Real.cos_pi_div_two] using Real.cos_le_cos_of_nonneg_of_le_pi
        (by linarith [Real.pi_pos] : 0 ≤ Real.pi/2) hx.2.le ha
    have hsin' : Real.sin x ≤ Real.pi-x := by
      rw [← Real.sin_pi_sub x]
      have hh := (abs_le.mp (Real.abs_sin_sub_sin_le (Real.pi-x) 0)).2
      simpa [Real.sin_zero,abs_of_nonneg (sub_nonneg.mpr hx.2.le)] using hh
    dsimp [k,areaSlope]
    apply (div_le_iff₀ (by linarith : 0<4*(1-Real.cos x))).2
    nlinarith only [hsin',mul_nonneg (sub_nonneg.mpr hx.2.le) (neg_nonneg.mpr hcos')]
  have hcone (ha : Real.pi/2 ≤ x) (z' : ℝ) (hz' : 0 ≤ z') (hz2 : z' ≤ 2) :
      k*z'+x/2 ≤ Real.pi/2 := by
    have hl := mul_le_mul_of_nonneg_right (hob ha) hz'
    have hu := mul_le_mul_of_nonneg_left hz2 (by linarith [hx.2] : 0 ≤ (Real.pi-x)/4)
    linarith
  have hsmall (ha : x ≤ 5/2) (hb : basePrice ≤ k) :
      D+x/2 ≤ constantPrice+basePrice*z := by
    have hstar := EndpointPrices.apex_price ⟨hx.1.le,ha⟩
    have hw := mul_le_mul_of_nonneg_left hzmax (sub_nonneg.mpr hb)
    dsimp only [constantPrice,basePrice] at hw ⊢
    nlinarith only [hstar,hw,hkey,hD]
  by_cases ht : x ≤ Real.pi/2
  · apply le_max_of_le_left
    by_cases hb : basePrice ≤ k
    · exact hsmall (by linarith [Real.pi_lt_d20]) hb
    · have hh := mul_le_mul_of_nonneg_right (le_of_not_ge hb) hz
      dsimp [constantPrice,basePrice] at *
      linarith [Real.pi_lt_d20]
  · have ho := le_of_not_ge ht
    by_cases hzc : z ≤ cut
    · exact le_max_of_le_right ((add_le_add hD (le_refl (x/2))).trans (hcone ho z hz (hzc.trans hc2)))
    · have hcz := le_of_not_ge hzc
      apply le_max_of_le_left
      by_cases hb : basePrice ≤ k
      · apply hsmall _ hb
        by_contra! hlarge
        have hsmallSin := (Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ end_sine_check).2
        push_cast at hsmallSin
        have hval : Real.sin x ≤ Real.sin (5/2:ℝ) := by
          rw [← Real.sin_pi_sub x,← Real.sin_pi_sub (5/2:ℝ)]
          apply Real.sin_le_sin_of_le_of_le_pi_div_two
          · linarith [hx.2,Real.pi_pos]
          · linarith [Real.pi_lt_d20]
          · linarith
        have hsq := mul_self_le_mul_self hsin.le (hval.trans hsmallSin)
        nlinarith only [hzmax,hcl,hcz,hsq]
      · have hh := mul_le_mul_of_nonneg_right (le_of_not_ge hb) (sub_nonneg.mpr hcz)
        have hbound := hcone ho cut hc0 hc2
        calc
          D + x / 2 ≤ k * z + x / 2 := add_le_add hD le_rfl
          _ = k * (z - cut) + (k * cut + x / 2) := by ring
          _ ≤ basePrice * (z - cut) + Real.pi / 2 := add_le_add hh hbound
          _ = _ := by rw [← hcut]; ring

private theorem area_le_opposite_slope {n : ℕ} {c : Fin n → Point} {R : ℝ}
    (h : NormalizedCover c R) {o : Fin n} (f : IncidentFace c o) :
    area f.val ≤ areaSlope (faceAngle f)*(oppositeLength f)^2 := by
  let x := faceAngle f
  let u := ray₀ f
  let v := ray₁ f
  have ht : x∈Set.Ioo (0:ℝ) Real.pi := angle_pos_lt_pi_of_cross_ne (face_cross_ne h f)
  have hc : 0 < 1-Real.cos x := by
    have hcos := Real.strictAntiOn_cos ⟨(le_rfl : (0:ℝ) ≤ 0),Real.pi_pos.le⟩ ⟨ht.1.le,ht.2.le⟩ ht.1
    simpa only [Real.cos_zero,sub_pos] using hcos
  have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have he : (oppositeLength f)^2 = (length u)^2+(length v)^2-2*(length u*length v*Real.cos x) := by
    rw [show length u*length v*Real.cos x=dot u v from (gram u v).symm]
    simp only [oppositeLength,length_sq,u,v,ray₀,ray₁,sqNorm,vsub,dot]
    ring
  have hside : 2*length u*length v*(1-Real.cos x) ≤ (oppositeLength f)^2 := by
    rw [he]; nlinarith only [sq_nonneg (length u-length v)]
  have hcross : |cross u v| = length u*length v*Real.sin x := by
    by_cases hpos : 0≤cross u v
    · rw [abs_of_nonneg hpos]; exact cross_eq_of_nonneg hpos
    · rw [abs_of_neg (lt_of_not_ge hpos),cross_eq_of_nonpos (le_of_not_ge hpos),neg_neg]
      rfl
  have harea := area_at_site h f
  change area f.val ≤ |cross u v|/2 at harea
  rw [hcross] at harea
  have hprice : area f.val ≤ areaSlope x*(oppositeLength f)^2 := by
    have hk : (4*(1-Real.cos x))*areaSlope x=Real.sin x := by
      dsimp [areaSlope]; field_simp [hc.ne']
    have hb := mul_le_mul_of_nonneg_left hside hs.le
    have ha := mul_le_mul_of_nonneg_left harea (by linarith : 0≤4*(1-Real.cos x))
    by_contra! hn
    have hf := mul_lt_mul_of_pos_left hn (by linarith : 0<4*(1-Real.cos x))
    rw [←mul_assoc,hk] at hf
    nlinarith only [hb,ha,hf]
  exact hprice

/-- The physical circumradius of the named original face controls its area. -/
theorem triangle_own_radius {n : ℕ} {c : Fin n → Point} {R : ℝ}
    (h : NormalizedCover c R) {o : Fin n} (f : IncidentFace c o) :
    area f.val ≤ (faceRadius f)^2 * height (faceAngle f) := by
  have hh := area_le_opposite_slope h f
  rw [opposite_sine h f] at hh
  let x := faceAngle f
  have hx : x ∈ Set.Ioo (0 : ℝ) Real.pi := angle_pos_lt_pi_of_cross_ne (face_cross_ne h f)
  have hc : Real.cos x < 1 := by
    simpa only [Real.cos_zero] using Real.strictAntiOn_cos
      ⟨(le_rfl : (0:ℝ) ≤ 0),Real.pi_pos.le⟩ ⟨hx.1.le,hx.2.le⟩ hx.1
  have k : areaSlope x*(4*(Real.sin x)^2)=height x := by
    dsimp only [areaSlope,height]
    field_simp [show 1-Real.cos x ≠ 0 from ne_of_gt (by linarith)]
    nlinarith only [congrArg (fun y : ℝ => 4*Real.sin x*y) (Real.sin_sq_add_cos_sq x)]
  have he : areaSlope x*(2*faceRadius f*Real.sin x)^2=(faceRadius f)^2*height x := by
    rw [←k]
    ring
  exact hh.trans_eq he

/-- Geometric bound for an original triangle, using its squared opposite edge and
its true angle at the named site. Both terms are normalized by the same fixed radius. -/
theorem original_triangle_price {n : ℕ} {c : Fin n → Point}
    (h : NormalizedCover c workingUpper) {o : Fin n} (f : IncidentFace c o) :
    Geometry.UnitDiskVoronoi.VoronoiStarArea.area f.val/workingUpper^2+faceAngle f/2 ≤
      max (constantPrice+basePrice*(oppositeLength f)^2/workingUpper^2) (Real.pi/2) := by
  let x := faceAngle f
  let z := (oppositeLength f)^2/workingUpper^2
  have hp : 0 < workingUpper^2 := sq_pos_of_pos workingUpper_pos
  have ht : x∈Set.Ioo (0:ℝ) Real.pi := angle_pos_lt_pi_of_cross_ne (face_cross_ne h f)
  have hprice := area_le_opposite_slope h f
  obtain ⟨hr0,hrU⟩ := radius_bound h f
  have hbound : z ≤ 4*(Real.sin x)^2 := by
    apply (div_le_iff₀ hp).2
    rw [opposite_sine h f]
    have hsq := mul_self_le_mul_self hr0 hrU
    nlinarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg (Real.sin x))]
  have hnorm : area f.val/workingUpper^2 ≤ areaSlope x*z := by
    simpa only [z,mul_div_assoc] using div_le_div_of_nonneg_right hprice hp.le
  have hfin := scalar_apex_price (D := area f.val/workingUpper^2) ht
    (show 0 ≤ z from div_nonneg (sq_nonneg _) hp.le) hbound hnorm
  simpa only [x,z,mul_div_assoc] using hfin

end
end DiskCovering.N26.Lower.Minimality
