module

public import DiskCovering.N29.Lower.B16.SmallEarPrice
meta import DiskCovering.N29.Lower.B16.SmallEarPrice

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenThreeOwner.Price
open B18.Classification.Eighteen Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial B17.Classification.SeventeenEleven.Domain
open B17.Classification.SeventeenThreeEars (cell rows)
open SixteenSmallEar.Price (angles cached_at feeAt)
open scoped BigOperators
def rate : ℚ := 27
def base : ℚ := 59/10
def regular : ℚ := -1014/125
def group : ℚ := -3336/125
def adj : Vector ℚ 48 := Vector.ofFn (fun i=>(List.finRange 48).foldl (fun a j=>min a (feeAt rate false i j)) 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem amounts : ∀ i j : Fin 48,regular≤feeAt rate false i j ∧ adj.get i≤feeAt rate false i j ∧
    adj.get j≤feeAt rate false i j ∧ group≤adj.get i+adj.get j+(base-rate)*((angles true).get i+(angles true).get j) ∧
    (angles false).get i+(angles false).get j≤45/100 := by native_decide
theorem surplus : 40*(13/10:ℚ)<11*regular+group+rate*(2*(3141592/1000000)) := by norm_num [regular,group,rate]
noncomputable section
theorem endpoint {i : Fin 48} {x : ℝ} (b : Bool) (hx : Contains (cell i) x) :
    B17.Classification.SeventeenEleven.Ear.Compound.Price.turnLimit b x≤((angles b).get i:ℝ) := by
  rw [cached_at];exact B17.Classification.SeventeenEleven.Ear.Compound.Price.angle_sound (rows b i).1 (rows b i).2 hx
theorem small {i j : Fin 48} {x y t : ℝ} (a : Contains (cell i) x) (b : Contains (cell j) y)
    (_t0 : 0≤t) (up : t≤beta B18.Classification.Eighteen.Chord.q x+beta B18.Classification.Eighteen.Chord.q y) : t≤45/100 := by
  have bound := add_le_add (endpoint false a) (endpoint false b)
  have scalar : ((angles false).get i:ℝ)+((angles false).get j:ℝ)≤45/100 := by
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 (amounts i j).2.2.2.2
  exact up.trans (bound.trans scalar)
theorem cheap {x y t : ℝ} (a : Contains ownerRange x) (b : Contains ownerRange y) (t0 : 0≤t) (up : t≤45/100) :
    (base:ℝ)*t≤x*y/2*Real.sin t := by
  let L:ℝ:=(B18.Classification.Eighteen.Chord.q:ℝ)-1
  have L0 : 0≤L := by norm_num [L,B18.Classification.Eighteen.Chord.q]
  have l : L≤x := by simpa only [L, ownerRange, Rat.cast_sub, Rat.cast_one] using a.1
  have r : L≤y := by simpa only [L, ownerRange, Rat.cast_sub, Rat.cast_one] using b.1
  have prod:=mul_le_mul l r L0 (L0.trans l)
  have t3:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t0 up 2) t0
  have sn:=Real.sin_ge_sub_cube t0
  have slope : (1-(45/100:ℝ)^2/6)*t≤Real.sin t := by nlinarith only [t3,sn]
  have sine := Real.sin_nonneg_of_nonneg_of_le_pi t0 (by linarith only [up,Real.pi_gt_d2])
  have A:=mul_le_mul_of_nonneg_right prod sine
  have B:=mul_le_mul_of_nonneg_left slope (mul_nonneg L0 L0)
  have C:=mul_le_mul_of_nonneg_right (show (base:ℝ)≤L*L/2*(1-(45/100:ℝ)^2/6) by norm_num [base,L,B18.Classification.Eighteen.Chord.q]) t0
  linarith only [A,B,C]
end
end DiskCovering.N29.Lower.B16.Classification.SixteenThreeOwner.Price
