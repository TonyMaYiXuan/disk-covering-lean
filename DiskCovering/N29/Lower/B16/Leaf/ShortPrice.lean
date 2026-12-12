module

public import DiskCovering.N29.Lower.B16.ThreeOwnerPrice
meta import DiskCovering.N29.Lower.B16.ThreeOwnerPrice

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.ShortPrice
open Exact.Interval B18.Classification.Eighteen B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.Classification.TenInnerRadial
open B17.Classification.SeventeenThreeEars (cell)
def price (large : Bool) : ℚ := if large then 20 else 29/2
def lengthCap (large : Bool) : ℚ := if large then 3 else 5/2
def scalar (large : Bool) : ℚ := if large then -1267/250 else -1377/500
def joint (large : Bool) : ℚ := if large then -521/25 else -2711/250
def width (large : Bool) : ℕ := if large then 3 else 2
def ends (g : Bool) : Vector ℚ 48 := Vector.ofFn (fun i=>let s:=lengthCap g/(2*(cell i).lo);s+s^3/5)
def straight (g : Bool) (i j : Fin 48) := DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar.Price.feeAt (price g) false i j
def skip (g : Bool) (i j : Fin 48) :=
  let u:=(ends g).get i+(ends g).get j
  u*min 0 ((cell i).lo*(cell j).lo/2*(1-u^2/6)-price g)
def adjacent (g : Bool) : Vector ℚ 48 := Vector.ofFn (fun i=>(List.finRange 48).foldl (fun a j=>min a (straight g i j)) 0)
theorem arcs : ∀ g (i : Fin 48),Exact.Interval.InverseTrigUpper.asinCheck (lengthCap g/2/(cell i).lo) ((ends g).get i)=true := by native_decide
private def endsFalse : Vector ℚ 48 := ends false
private def endsTrue : Vector ℚ 48 := ends true
private def adjFalse : Vector ℚ 48 := adjacent false
private def adjTrue : Vector ℚ 48 := adjacent true
private theorem fees_false : ∀ (i j : Fin 48), scalar false ≤ straight false i j ∧
    adjFalse.get i ≤ straight false i j ∧ adjFalse.get j ≤ straight false i j ∧
    joint false ≤ adjFalse.get i + (let u := endsFalse.get i + endsFalse.get j; u * min 0 ((cell i).lo * (cell j).lo / 2 * (1 - u ^ 2 / 6) - price false)) + adjFalse.get j ∧
    endsFalse.get i + endsFalse.get j ≤ 3 / 2 := by native_decide
private theorem fees_true : ∀ (i j : Fin 48), scalar true ≤ straight true i j ∧
    adjTrue.get i ≤ straight true i j ∧ adjTrue.get j ≤ straight true i j ∧
    joint true ≤ adjTrue.get i + (let u := endsTrue.get i + endsTrue.get j; u * min 0 ((cell i).lo * (cell j).lo / 2 * (1 - u ^ 2 / 6) - price true)) + adjTrue.get j ∧
    endsTrue.get i + endsTrue.get j ≤ 3 / 2 := by native_decide
theorem fees : ∀ g (i j : Fin 48),scalar g≤straight g i j ∧ (adjacent g).get i≤straight g i j ∧ (adjacent g).get j≤straight g i j ∧
    joint g≤(adjacent g).get i+skip g i j+(adjacent g).get j ∧ (ends g).get i+(ends g).get j≤3/2
  | false => fees_false
  | true => fees_true
def floor (g : Bool) : ℚ := if g then 11174/3125 else 51771/125000
theorem budget (g : Bool) : (38-(width g:ℚ))*(13/10)+floor g=(14-(width g:ℚ))*scalar g+joint g+price g*(2*(3141592/1000000)) := by
  cases g <;> norm_num [floor,scalar,joint,price,width]
noncomputable section
theorem bound (g : Bool) {j : Fin 48} {x : ℝ} (inside : Contains (cell j) x) : Real.arcsin ((lengthCap g:ℝ)/2/x)≤((ends g).get j:ℝ) := by
  have p : (0:ℝ)<(cell j).lo := by exact_mod_cast (B17.Classification.SeventeenThreeEars.rows true j).2
  apply Exact.Interval.InverseTrigUpper.asin_sound (arcs g j)
  push_cast;exact div_le_div_of_nonneg_left (by cases g <;> norm_num [lengthCap]) p inside.1

theorem charge (g : Bool) {i j : Fin 48} {x y t : ℝ} (left : Contains (cell i) x) (right : Contains (cell j) y)
    (t0 : 0≤t) (up : t≤Real.arcsin ((lengthCap g:ℝ)/2/x)+Real.arcsin ((lengthCap g:ℝ)/2/y)) :
    (price g:ℝ)*t+(skip g i j:ℝ)≤x*y/2*Real.sin t := by
  let u:=(ends g).get i+(ends g).get j
  have limited : t≤(u:ℝ) := up.trans (by simpa [u] using add_le_add (bound g left) (bound g right))
  have hi : (u:ℝ)≤3/2 := by
    have h : u ≤ (3/2:ℚ) := (fees g i j).2.2.2.2
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 h
  have cube := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t0 limited 2) t0
  have slope : (1-(u:ℝ)^2/6)*t≤Real.sin t := by nlinarith only [cube,Real.sin_ge_sub_cube t0]
  have sine := Real.sin_nonneg_of_nonneg_of_le_pi t0 (by linarith only [hi,limited,Real.pi_gt_d2])
  have pa : 0<((cell i).lo:ℝ) := by exact_mod_cast (B17.Classification.SeventeenThreeEars.rows true i).2
  have pb : 0<((cell j).lo:ℝ) := by exact_mod_cast (B17.Classification.SeventeenThreeEars.rows true j).2
  have prod := mul_le_mul_of_nonneg_right (mul_le_mul left.1 right.1 pb.le (pa.le.trans left.1)) sine
  have val := mul_le_mul_of_nonneg_left slope (mul_nonneg pa.le pb.le)
  let m := ((cell i).lo:ℝ)*((cell j).lo:ℝ)/2*(1-(u:ℝ)^2/6)-(price g:ℝ)
  have pr : (skip g i j:ℝ)=(u:ℝ)*min 0 m := by simp [skip,u,m]
  have paid : (u:ℝ)*min 0 m≤t*m := (mul_le_mul_of_nonpos_right limited (min_le_left 0 m)).trans
    (mul_le_mul_of_nonneg_left (min_le_right 0 m) t0)
  have cost:=pr.le.trans paid;dsimp only [m] at cost
  nlinarith only [cost,prod,val]
end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.ShortPrice
