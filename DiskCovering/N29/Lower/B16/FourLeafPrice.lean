module

public import DiskCovering.N29.Lower.B16.ThreeOwnerPrice
meta import DiskCovering.N29.Lower.B16.ThreeOwnerPrice

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf.Price
open Exact.Interval B18.Classification.Eighteen B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.Classification.TenInnerRadial
open B17.Classification.SeventeenThreeEars (cell)
def rate : ℚ := 30
def scalar : ℚ := -943/100
def triple : ℚ := -22377/500
def ends : Vector ℚ 48 := Vector.ofFn (fun i=>let s:=2/(cell i).lo;s+s^3/5)
def straight (i j : Fin 48) := SixteenSmallEar.Price.feeAt rate false i j
def skip (i j : Fin 48) :=
  let u:=ends.get i+ends.get j
  u*min 0 ((cell i).lo*(cell j).lo/2*(1-u^2/6)-rate)
def adjacent : Vector ℚ 48 := Vector.ofFn (fun i=>(List.finRange 48).foldl (fun a j=>min a (straight i j)) 0)
theorem arcs : ∀ i : Fin 48,Exact.Interval.InverseTrigUpper.asinCheck (2/(cell i).lo) (ends.get i)=true := by native_decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fees : ∀ i j : Fin 48,scalar≤straight i j ∧ adjacent.get i≤straight i j ∧ adjacent.get j≤straight i j ∧
    triple≤adjacent.get i+skip i j+adjacent.get j ∧ ends.get i+ends.get j≤3/2 := by native_decide
theorem budget : 36*(13/10:ℚ)+2<10*scalar+triple+rate*(2*(3141592/1000000)) := by norm_num [scalar,triple,rate]
noncomputable section
theorem bound {j : Fin 48} {x : ℝ} (inside : Contains (cell j) x) : Real.arcsin (2/x)≤(ends.get j:ℝ) := by
  have p : (0:ℝ)<(cell j).lo := by exact_mod_cast (B17.Classification.SeventeenThreeEars.rows true j).2
  apply Exact.Interval.InverseTrigUpper.asin_sound (arcs j)
  push_cast;rw [div_le_div_iff₀ (p.trans_le inside.1) p];linarith only [inside.1]

theorem charge {i j : Fin 48} {x y t : ℝ} (left : Contains (cell i) x) (right : Contains (cell j) y)
    (t0 : 0≤t) (up : t≤Real.arcsin (2/x)+Real.arcsin (2/y)) :
    (rate:ℝ)*t+(skip i j:ℝ)≤x*y/2*Real.sin t := by
  let u:=ends.get i+ends.get j
  have limited : t≤(u:ℝ) := up.trans (by simpa [u] using add_le_add (bound left) (bound right))
  have hi : (u:ℝ)≤3/2 := by
    have h : u ≤ (3/2:ℚ) := (fees i j).2.2.2.2
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 h
  have cube := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t0 limited 2) t0
  have slope : (1-(u:ℝ)^2/6)*t≤Real.sin t := by nlinarith only [cube,Real.sin_ge_sub_cube t0]
  have sine := Real.sin_nonneg_of_nonneg_of_le_pi t0 (by linarith only [hi,limited,Real.pi_gt_d2])
  have pa : 0<((cell i).lo:ℝ) := by exact_mod_cast (B17.Classification.SeventeenThreeEars.rows true i).2
  have pb : 0<((cell j).lo:ℝ) := by exact_mod_cast (B17.Classification.SeventeenThreeEars.rows true j).2
  have prod := mul_le_mul_of_nonneg_right (mul_le_mul left.1 right.1 pb.le (pa.le.trans left.1)) sine
  have val := mul_le_mul_of_nonneg_left slope (mul_nonneg pa.le pb.le)
  let m := ((cell i).lo:ℝ)*((cell j).lo:ℝ)/2*(1-(u:ℝ)^2/6)-(rate:ℝ)
  have pr : (skip i j:ℝ)=(u:ℝ)*min 0 m := by simp [skip,u,m]
  have paid : (u:ℝ)*min 0 m≤t*m := (mul_le_mul_of_nonpos_right limited (min_le_left 0 m)).trans
    (mul_le_mul_of_nonneg_left (min_le_right 0 m) t0)
  have cost:=pr.le.trans paid;dsimp only [m] at cost
  nlinarith only [cost,prod,val]
end
end DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf.Price
