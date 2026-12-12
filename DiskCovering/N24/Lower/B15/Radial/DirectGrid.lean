module

public import DiskCovering.N24.Lower.B15.Radial.DirectData
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
meta import DiskCovering.N24.Lower.B15.Radial.DirectData

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Radial.DirectPrice
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open Energy.SupportCapacity DiskCovering.N24.Lower.B15.Radial.SevenGapData
open scoped BigOperators
noncomputable section

abbrev Bin := Fin 4096
def unit : Int := 10^7
def radiusInt (k : Bin) := radialWords.getD k.val 0
def low (k : Bin) : ℚ := (k.val:ℚ)*cap/4096
def high (k : Bin) : ℚ := ((k.val:ℚ)+1)*cap/4096
def xlo (k : Bin) : ℚ := (314159/100000)*low k
def xhi (k : Bin) : ℚ := (314160/100000)*high k
def smin (k : Bin) : ℚ := max 0 (xlo k-(xhi k)^3/6)
def cmin (k : Bin) : ℚ := 1-(xhi k)^2/2
def tmin (k : Bin) : ℚ := (radiusInt k:ℚ)/10^7
def radicalCap (k : Bin) : ℚ := cmin k-r*(tmin k+1)
def gridCheck (k : Bin) := decide (0≤low k ∧ low k≤high k ∧ high k≤cap ∧
  0≤radicalCap k ∧ r^2-(smin k)^2≤(radicalCap k)^2 ∧ 0≤tmin k)
private theorem grid_verified : ∀ k,gridCheck k=true := by native_decide

theorem choose_bin {a : ℝ} (ha : a∈physicalDomain comparisonRadius) :
    ∃ k : Bin,(low k:ℝ)≤a ∧ a≤(high k:ℝ) := by
  have cp : 0<(cap:ℝ) := by norm_num [cap]
  have hi := ha.2.trans arc_cap
  by_cases h : a=(cap:ℝ)
  · refine ⟨4095,?_⟩; rw [h]; norm_num [low,high,cap]
  let y := 4096*a/(cap:ℝ)
  let i := ⌊y⌋₊
  have y0 : 0≤y := div_nonneg (mul_nonneg (by norm_num) ha.1) cp.le
  have yl : (i:ℝ)≤y := Nat.floor_le y0
  have yh : y<(i:ℝ)+1 := Nat.lt_floor_add_one _
  have yhi : y<4096 := (div_lt_iff₀ cp).mpr (by linarith [lt_of_le_of_ne hi h])
  have hn : i<4096 := by exact_mod_cast (yl.trans_lt yhi)
  refine ⟨⟨i,hn⟩,?_⟩
  have a1 := (le_div_iff₀ cp).mp yl
  have a2 := (div_lt_iff₀ cp).mp yh
  have hcap : (cap : ℝ) = 9861 / 125000 := by norm_num [cap]
  rw [hcap] at a1 a2
  dsimp only [low,high]
  push_cast
  exact ⟨by linarith only [a1], by linarith only [a2]⟩

theorem grid_floor {a : ℝ} (ha : a∈physicalDomain comparisonRadius) (k : Bin)
    (hit : (low k:ℝ)≤a ∧ a≤(high k:ℝ)) :
    (tmin k:ℝ)≤radialT comparisonRadius a-1 := by
  obtain ⟨l0,_,_,cap0,roots,_⟩ := of_decide_eq_true (grid_verified k)
  have x0 := mul_nonneg Real.pi_pos.le ha.1
  have piLo : ((314159/100000:ℚ):ℝ)≤Real.pi := by norm_num; linarith [Real.pi_gt_d6]
  have piHi : Real.pi≤((314160/100000:ℚ):ℝ) := by norm_num; linarith [Real.pi_lt_d6]
  push_cast at piLo piHi
  have x1 : (xlo k:ℝ)≤Real.pi*a := by
    dsimp [xlo]; push_cast
    exact mul_le_mul piLo hit.1 (by exact_mod_cast l0) Real.pi_pos.le
  have x2 : Real.pi*a≤(xhi k:ℝ) := by
    dsimp [xhi]; push_cast
    exact mul_le_mul piHi hit.2 ha.1 (by norm_num)
  have u0 : 0<comparisonRadius := by norm_num [comparisonRadius,comparisonQ]
  obtain ⟨s0,_,_⟩ := Energy.SupportCapacity.ThirdRadius.trig_bounds u0 (by norm_num [comparisonRadius,comparisonQ]) ha
  have s : (smin k:ℝ)≤Real.sin (Real.pi*a) := by
    rw [smin,Rat.cast_max]
    apply max_le (by simpa using s0)
    push_cast
    linarith [Real.sin_ge_sub_cube x0,pow_le_pow_left₀ x0 x2 3]
  have c : (cmin k:ℝ)≤Real.cos (Real.pi*a) := by
    dsimp [cmin]; push_cast
    linarith [Real.one_sub_sq_div_two_le_cos (x:=Real.pi*a),pow_le_pow_left₀ x0 x2 2]
  have rc : (r : ℝ) = comparisonRadius := by norm_num [r, comparisonRadius, comparisonQ]
  have rr : ((r^2-(smin k)^2 : ℚ) : ℝ) ≤ (((radicalCap k)^2 : ℚ) : ℝ) := by exact_mod_cast roots
  rw [Rat.cast_sub, Rat.cast_pow, Rat.cast_pow, Rat.cast_pow, rc] at rr
  have ss : (0:ℝ)≤smin k := by unfold smin; push_cast; exact le_max_left _ _
  have root : radialRoot comparisonRadius a≤(radicalCap k:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by exact_mod_cast cap0, by linarith [pow_le_pow_left₀ ss s 2]⟩
  change Real.sqrt _ ≤ _ at root
  unfold radicalCap at root
  rw [Rat.cast_sub, Rat.cast_mul, rc, Rat.cast_add, Rat.cast_one] at root
  apply le_sub_iff_add_le.mpr
  apply (le_div_iff₀ u0).mpr
  unfold outerRadius radialRoot
  change _ ≤ Real.cos (Real.pi*a)-_
  change Real.sqrt _≤(cmin k:ℝ)-comparisonRadius*((tmin k:ℝ)+1) at root
  linarith

end
end DiskCovering.N24.Lower.B15.Radial.DirectPrice
