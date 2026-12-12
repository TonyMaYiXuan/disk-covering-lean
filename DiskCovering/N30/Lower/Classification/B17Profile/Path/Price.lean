module

public import DiskCovering.N30.Lower.Classification.B17Profile.NineGraph
meta import DiskCovering.N30.Lower.Classification.B17Profile.NineGraph

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.Path.SeventeenProfile
open DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile (chordCapacity)

open DiskCovering.N30.Lower.B16.StarAngleSupport DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open scoped BigOperators
noncomputable section

private theorem domain {x : ℝ} (hx : x∈Set.Icc 0 Real.pi) :
    ((0:ℚ):ℝ)≤x ∧ x≤((13/4:ℚ):ℝ) := by
  norm_num
  exact ⟨hx.1,by linarith [hx.2,Real.pi_lt_d2]⟩

set_option maxRecDepth 2000 in
theorem positive_price {x : ℝ} (hx : x∈Set.Icc 0 Real.pi) :
    faceSupport x+(1/20)*x≤1.353 := by
  have h:=check_sound (k:=1/20) (cap:=1353/1000) 16 (x:=x) (a:=0) (b:=13/4)
    (by native_decide) (domain hx)
  norm_num at h ⊢
  linarith only [h]

set_option maxRecDepth 2000 in
theorem negative_price {x : ℝ} (hx : x∈Set.Icc 0 Real.pi) :
    faceSupport x-(3/5)*x≤0.739 := by
  have h:=check_sound (k:=-(3/5)) (cap:=739/1000) 16 (x:=x) (a:=0) (b:=13/4)
    (by native_decide) (domain hx)
  norm_num at h ⊢
  linarith only [h]

theorem paired {d : ℝ} (d0 : 0≤d) (d1 : d≤1) :
    chordCapacity (3/5) d+chordCapacity (-(1/2)) d≤2.706 := by
  let a:=Real.arcsin d
  let t:=Real.sqrt (1-d^2)
  have low : 0≤a:=Real.arcsin_nonneg.mpr d0
  have high : a≤Real.pi/2:=Real.arcsin_le_pi_div_two _
  have sine : Real.sin a=d:=Real.sin_arcsin (by linarith) d1
  have cosine : Real.cos a=t:=Real.cos_arcsin _
  have p:=positive_price (x:=a) ⟨low,by linarith [Real.pi_pos]⟩
  simp only [faceSupport,sine,cosine] at p
  have dt : 0≤d*t:=mul_nonneg d0 (Real.sqrt_nonneg _)
  change max (d*(1+t)+(3/5)*a) (d*(1-t)+(3/5)*(Real.pi-a))+
    max (d*(1+t)+(-(1/2))*a) (d*(1-t)+(-(1/2))*(Real.pi-a))≤2.706
  rw [max_eq_left (by linarith only [dt,high] : d*(1-t)+(-(1/2))*(Real.pi-a)≤d*(1+t)+(-(1/2))*a),
    ←max_add_add_right]
  apply max_le
  · linarith only [p]
  · by_cases left : a≤0.9
    · have h:=Real.sin_le low
      rw [sine] at h
      linarith only [left,h,Real.pi_lt_d6]
    by_cases right : 1.08≤a
    · linarith only [d1,right,Real.pi_lt_d6]
    · have inc:=Real.sin_le_sin_of_le_of_le_pi_div_two
        (show -(Real.pi/2)≤a by linarith [Real.pi_pos]) (show 1.08≤Real.pi/2 by linarith [Real.pi_gt_d2])
        (le_of_not_ge right)
      have h : Exact.Interval.RationalTrig.checkSinRadian (108/100) (-1) (883/1000)=true:=by native_decide
      have c:=(Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ h).2
      rw [sine] at inc
      norm_num only [Rat.cast_ofNat,Rat.cast_div] at c
      linarith only [inc,c,lt_of_not_ge left,Real.pi_lt_d6]

end
end DiskCovering.N30.Lower.Classification.B17Profile.Path.SeventeenProfile
