module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea
public import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality

open Geometry.UnitDiskVoronoi.VoronoiStarArea
noncomputable section

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tangent_checks :
    Exact.Interval.RationalTrig.checkCosRadian (861384/1000000) (65138798/100000000) (65138800/100000000) = true ∧
    Exact.Interval.RationalTrig.checkSinRadian (861384/1000000) 0 (75874482/100000000) = true ∧
    Exact.Interval.RationalTrig.checkCosRadian (922395/1000000) (60391295/100000000) (60391297/100000000) = true ∧
    Exact.Interval.RationalTrig.checkSinRadian (922395/1000000) 0 (79705029/100000000) = true := by
  decide +kernel

private theorem sqrt_three_lower : (173205:ℝ)/100000 < Real.sqrt 3 := by
  have hh := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  by_contra! h
  have hs := mul_self_le_mul_self (Real.sqrt_nonneg 3) h
  nlinarith

private theorem rational_tangent {m a x s lo hi y target : ℝ}
    (hm : 0 ≤ m) (ha : a ∈ Set.Icc (0:ℝ) (Real.pi/3)) (hx : x ∈ Set.Icc (0:ℝ) Real.pi)
    (hlo : 0 ≤ lo) (hc : lo ≤ Real.cos a ∧ Real.cos a ≤ hi)
    (hs : 0 ≤ Real.sin a ∧ Real.sin a ≤ s)
    (ht0 : 1/2 ≤ m*(2*lo^2+lo-1)) (ht1 : m*(2*hi^2+hi-1) ≤ 50001/100000)
    (htop : m*(s*(1+hi)) ≤ y)
    (hbudget : target ≤ m*(3*(173205/100000)/4) + a/2 - y - 4/100000) :
    target ≤ m*(A-height x)+x/2 := by
  have hc0 := hlo.trans hc.1
  have hlow := mul_self_le_mul_self hlo hc.1
  have hhigh := mul_self_le_mul_self hc0 hc.2
  have hmlo : m*(2*lo^2+lo-1) ≤ m*Geometry.UnitDiskVoronoi.VoronoiStarArea.slope a := by
    apply mul_le_mul_of_nonneg_left _ hm
    dsimp [Geometry.UnitDiskVoronoi.VoronoiStarArea.slope]
    nlinarith only [hc.1,hlow]
  have hmhi : m*Geometry.UnitDiskVoronoi.VoronoiStarArea.slope a ≤ m*(2*hi^2+hi-1) := by
    apply mul_le_mul_of_nonneg_left _ hm
    dsimp [Geometry.UnitDiskVoronoi.VoronoiStarArea.slope]
    nlinarith only [hc.2,hhigh]
  have hH : m*height a ≤ y := by
    apply le_trans _ htop
    apply mul_le_mul_of_nonneg_left _ hm
    exact mul_le_mul hs.2 (by linarith : 1+Real.cos a ≤ 1+hi) (by linarith) (hs.1.trans hs.2)
  have hdelta : 0 ≤ m*Geometry.UnitDiskVoronoi.VoronoiStarArea.slope a-1/2 := by linarith only [ht0,hmlo]
  have hdelta' : m*Geometry.UnitDiskVoronoi.VoronoiStarArea.slope a-1/2 ≤ 1/100000 := by linarith only [ht1,hmhi]
  have hx4 : x-a ≤ 4 := by linarith [hx.2,ha.1,Real.pi_lt_d20]
  have herr := mul_le_mul_of_nonneg_left hx4 hdelta
  have hstar := mul_le_mul_of_nonneg_left (supporting ha hx) hm
  have harea := mul_le_mul_of_nonneg_left sqrt_three_lower.le hm
  dsimp [A]
  nlinarith only [hbudget,hH,hstar,harea,herr,hdelta' ]

/-- Full-domain price for an original OII corner. -/
theorem single_inner_price {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) Real.pi) :
    (4766:ℝ)/10000 ≤ A-height x+x/2 := by
  obtain hC := Exact.Interval.RationalTrig.cosRadianBounds_sound _ _ _ tangent_checks.1
  obtain hS := Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ tangent_checks.2.1
  push_cast at hC hS
  have hh := rational_tangent (m := (1:ℝ)) (a := 861384/1000000) (x := x)
    (y := 1252983/1000000) (target := 4766/10000) (by norm_num)
    ⟨by norm_num,by linarith [Real.pi_gt_three]⟩ hx (by norm_num) hC hS
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa only [one_mul] using hh

/-- Price when two adjacent actual faces pay a full and a half angle deficit. -/
theorem paired_inner_price {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) Real.pi) :
    (4920:ℝ)/10000 ≤ (3/2)*(A-height x)+x/2 := by
  obtain hC := Exact.Interval.RationalTrig.cosRadianBounds_sound _ _ _ tangent_checks.2.2.1
  obtain hS := Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ tangent_checks.2.2.2
  push_cast at hC hS
  exact rational_tangent (m := (3:ℝ)/2) (a := 922395/1000000) (x := x)
    (y := 1917600/1000000) (target := 4920/10000) (by norm_num)
    ⟨by norm_num,by linarith [Real.pi_gt_three]⟩ hx (by norm_num) hC hS
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem obtuse_sector_price {x loss : ℝ} (hx : Real.pi/3 ≤ x) (hloss : 0 ≤ loss) :
    (4920:ℝ)/10000 ≤ loss+x/2 := by linarith [Real.pi_gt_three]

/-- The final two strict area separations use the same fifteen outer edges. -/
theorem fifteen_area_margins :
    18*A + 1/100 < 15*(-2176/1000) + 2*Real.pi*(7792/1000+1/2) + 8*(4920/10000) ∧
    18*A + 1/3 < 15*(-2176/1000) + 2*Real.pi*(7792/1000+1/2) + 9*(4766/10000) := by
  have ht : Real.sqrt 3 ≤ (1732051:ℝ)/1000000 := by
    by_contra! h
    have hg := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 1732051/1000000) h
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  dsimp [A]
  constructor <;> linarith [Real.pi_gt_d20]

end
end DiskCovering.N26.Lower.Minimality
