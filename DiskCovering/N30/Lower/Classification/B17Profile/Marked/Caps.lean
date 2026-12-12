module

public import DiskCovering.N30.Lower.Classification.B17Profile.Path.Exclusion
meta import DiskCovering.N30.Lower.Classification.B17Profile.Path.Exclusion

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.Marked.SeventeenProfile
open DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile (chordCapacity)
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.B16.StarAngleSupport DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open scoped BigOperators
noncomputable section

set_option maxRecDepth 2000 in
theorem support {k cap : ℚ} (checked : check k cap 16 0 (3141593/1000000)=true) {a : ℝ} (ha : a∈Set.Icc 0 Real.pi) :
    faceSupport a+(k:ℝ)*a≤cap := by
  apply check_sound 16 checked
  norm_num; exact ⟨ha.1,by linarith [ha.2,Real.pi_lt_d6]⟩

private theorem mix_high {a : ℝ} (lo : 0≤a) (hi : a≤Real.pi/2) :
    2*Real.sin a+(2/3)*Real.pi-(7/6)*a≤2.776 := by
  have mon {v : ℝ} (order : a≤v) (bound : v≤Real.pi/2) : Real.sin a≤Real.sin v:=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) bound order
  by_cases m0 : a≤0.8
  · linarith only [Real.sin_le lo,Real.pi_lt_d6,m0]
  by_cases m1 : a≤0.9
  · have c : Exact.Interval.RationalTrig.checkSinRadian (9/10) (-1) (784/1000)=true:=by native_decide
    have h:=(Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ c).2
    norm_num only [Rat.cast_div,Rat.cast_ofNat] at h
    linarith only [h,mon m1 (by linarith [Real.pi_gt_d4]),Real.pi_lt_d6,lt_of_not_ge m0]
  by_cases m2 : a≤1
  · have c : Exact.Interval.RationalTrig.checkSinRadian 1 (-1) (842/1000)=true:=by native_decide
    have h:=(Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ c).2
    norm_num only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] at h
    linarith only [h,mon m2 (by linarith [Real.pi_gt_d4]),Real.pi_lt_d6,lt_of_not_ge m1]
  by_cases m3 : a≤1.1
  · have c : Exact.Interval.RationalTrig.checkSinRadian (11/10) (-1) (892/1000)=true:=by native_decide
    have h:=(Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ c).2
    norm_num only [Rat.cast_div,Rat.cast_ofNat] at h
    linarith only [h,mon m3 (by linarith [Real.pi_gt_d4]),Real.pi_lt_d6,lt_of_not_ge m2]
  by_cases m4 : a≤1.15
  · have c : Exact.Interval.RationalTrig.checkSinRadian (115/100) (-1) (914/1000)=true:=by native_decide
    have h:=(Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ c).2
    norm_num only [Rat.cast_div,Rat.cast_ofNat] at h
    linarith only [h,mon m4 (by linarith [Real.pi_gt_d4]),Real.pi_lt_d6,lt_of_not_ge m3]
  · linarith only [Real.sin_le_one a,Real.pi_lt_d6,lt_of_not_ge m4]

private theorem pair {d p C : ℝ} (lo : 0≤d) (hi : d≤1)
    (same : ∀ a∈Set.Icc 0 Real.pi,faceSupport a+((p-1/2)/2)*a≤C/2)
    (mix : ∀ a∈Set.Icc 0 (Real.pi/2),2*Real.sin a+p*Real.pi-(p+1/2)*a≤C) :
    chordCapacity p d+chordCapacity (-(1/2)) d≤C := by
  let a:=Real.arcsin d
  let t:=Real.sqrt (1-d^2)
  have a0 : 0≤a:=Real.arcsin_nonneg.mpr lo
  have a1 : a≤Real.pi/2:=Real.arcsin_le_pi_div_two _
  have sa : Real.sin a=d:=Real.sin_arcsin (by linarith) hi
  have ca : Real.cos a=t:=Real.cos_arcsin _
  have h:=same a ⟨a0,by linarith [Real.pi_pos]⟩
  have k:=mix a ⟨a0,a1⟩
  simp only [faceSupport,sa,ca] at h k
  have dt:=mul_nonneg lo (Real.sqrt_nonneg (1-d^2))
  change 0≤d*t at dt
  unfold chordCapacity
  change max (d*(1+t)+p*a) (d*(1-t)+p*(Real.pi-a))+
    max (d*(1+t)+(-(1/2))*a) (d*(1-t)+(-(1/2))*(Real.pi-a))≤C
  rw [max_eq_left (by linarith only [a1,dt] : d*(1-t)+(-(1/2))*(Real.pi-a)≤d*(1+t)+(-(1/2))*a),
    ←max_add_add_right]
  exact max_le (by linarith only [h]) (by linarith only [k])

set_option maxRecDepth 2000 in
theorem pairs {d : ℝ} (lo : 0≤d) (hi : d≤1) :
    chordCapacity (2/3) d+chordCapacity (-(1/2)) d≤2.776 ∧
    chordCapacity (1/3) d+chordCapacity (-(1/2)) d≤2.428 ∧
    chordCapacity 0 d+chordCapacity (-(1/2)) d≤2.100 := by
  refine ⟨pair lo hi ?_ ?_,pair lo hi ?_ ?_,pair lo hi ?_ ?_⟩
  · intro a ha
    have h:=support (k:=1/12) (cap:=1388/1000) (by native_decide) ha
    norm_num only [Rat.cast_div,Rat.cast_ofNat] at h
    linarith only [h]
  · intro a ha; linarith only [mix_high ha.1 ha.2]
  · intro a ha
    have h:=support (k:=-(1/12)) (cap:=1214/1000) (by native_decide) ha
    norm_num only [Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat] at h
    linarith only [h]
  · intro a ha
    by_cases h : a≤1
    · linarith only [Real.sin_le ha.1,Real.pi_lt_d6,h]
    · linarith only [Real.sin_le_one a,Real.pi_lt_d6,lt_of_not_ge h]
  · intro a ha
    have h:=support (k:=-(1/4)) (cap:=1050/1000) (by native_decide) ha
    norm_num only [Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat] at h
    linarith only [h]
  · intro a ha; linarith only [Real.sin_le_one a,ha.1]

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem scaled_face (hU : D.rho≤upperRadius) {x : Fin D.m} (f : D.Face) (h : x∈f.val) :
    area f upperRadius≤faceSupport (angleAt x f) := by
  have scale : area f upperRadius≤area f D.rho:=div_le_div_of_nonneg_left (abs_nonneg _)
    (by have h:=DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D; positivity)
    (by have hr:=pow_le_pow_left₀ D.radius_nonneg hU 2; linarith only [hr])
  exact scale.trans (face_bound D.normalizedCover (DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D) f h)

set_option maxRecDepth 2000 in
theorem two_prices (hU : D.rho≤upperRadius) {x y : Fin D.m} (xy : x≠y)
    (f : D.Face) (hx : x∈f.val) (hy : y∈f.val) :
    area f upperRadius+(2/3)*angleAt x f+(1/3)*angleAt y f≤2.44 := by
  obtain ⟨v,hv,sum⟩:=remaining D.normalizedCover hx hy xy
  have a:=scaled_face D hU f hx
  have b:=scaled_face D hU f hv
  have u:=DiskCovering.N30.Lower.B16.StarAngleSupport.positive (angle_domain hx)
  have v:=support (k:=-(5/7)) (cap:=647/1000) (by native_decide) (angle_domain hv)
  norm_num only [Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat] at v
  linarith only [u,v,a,b,sum,Real.pi_lt_d6]

set_option maxRecDepth 2000 in
theorem one_prices (hU : D.rho≤upperRadius) {x : Fin D.m} (f : D.Face) (h : x∈f.val) :
    area f upperRadius+(2/3)*angleAt x f≤2.095 ∧ area f upperRadius+(1/3)*angleAt x f≤1.671 := by
  have bound:=scaled_face D hU f h
  have a:=support (k:=2/3) (cap:=2095/1000) (by native_decide) (angle_domain h)
  have b:=support (k:=1/3) (cap:=1671/1000) (by native_decide) (angle_domain h)
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at a b
  exact ⟨by linarith only [a,bound],by linarith only [b,bound]⟩

end
end DiskCovering.N30.Lower.Classification.B17Profile.Marked.SeventeenProfile
