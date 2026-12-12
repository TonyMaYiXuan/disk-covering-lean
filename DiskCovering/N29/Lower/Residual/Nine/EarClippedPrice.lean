module

public import DiskCovering.N29.Lower.B17.ThreeEarsExit
public import DiskCovering.N29.Lower.Classification.OriginalRimOrientation
meta import DiskCovering.N29.Lower.B17.ThreeEarsExit

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped
open Bridge.Receiver.BridgeLeaf (turnLimit)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.K11.Classification.SeventeenEleven.Ear B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain
open B17.Classification.SeventeenEleven.Ear.Compound Classification.OriginalArea Exact.Interval
open scoped BigOperators Classical
noncomputable section

def rate (two : Bool) : ℚ := if two then 64/5 else 589/50
def debit (two jump : Bool) : ℚ := if two then (if jump then 4041/1000 else 2071/1000) else (if jump then 3450/1000 else 1674/1000)
def allowance (two : Bool) : ℚ := if two then 53/20 else 98/25
def count (two : Bool) : ℕ := if two then 2 else 1
def theta (jump : Bool) : Vector ℚ 48 := Vector.ofFn (fun i => B17.Classification.SeventeenEleven.Ear.Compound.Price.angle jump (B17.Classification.SeventeenThreeEars.cell i))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem grid : ∀ two jump i j,let u:=(theta jump).get i+(theta jump).get j
    u≤1 ∧ -(debit two jump)≤u*min 0 ((B17.Classification.SeventeenThreeEars.cell i).lo*(B17.Classification.SeventeenThreeEars.cell j).lo/2*(1-u^2/6)-rate two) := by native_decide

theorem amount : ∀ two,((39-count two:ℕ):ℚ)*faceCap-allowance two≤
    rate two*(2*(3141592/1000000))-(17-2*(count two:ℚ))*debit two false-(count two:ℚ)*debit two true := by
  intro two
  cases two <;> norm_num [count,faceCap,allowance,rate,debit]

theorem edge (two jump : Bool) {i j : Fin 48} {x y t : ℝ}
    (left : Contains (B17.Classification.SeventeenThreeEars.cell i) x) (right : Contains (B17.Classification.SeventeenThreeEars.cell j) y)
    (pos : 0≤t) (cap : t≤B17.Classification.SeventeenEleven.Ear.Compound.Price.turnLimit jump x+B17.Classification.SeventeenEleven.Ear.Compound.Price.turnLimit jump y) :
    (rate two:ℝ)*t-(debit two jump:ℝ)≤x*y/2*Real.sin t := by
  obtain ⟨ca,pa⟩ := B17.Classification.SeventeenThreeEars.rows jump i
  obtain ⟨cb,pb⟩ := B17.Classification.SeventeenThreeEars.rows jump j
  let I:=B17.Classification.SeventeenThreeEars.cell i
  let J:=B17.Classification.SeventeenThreeEars.cell j
  let u:=B17.Classification.SeventeenEleven.Ear.Compound.Price.angle jump I+B17.Classification.SeventeenEleven.Ear.Compound.Price.angle jump J
  have limited : t≤(u:ℝ) := by
    apply cap.trans
    simpa only [u,I,J,Rat.cast_add] using (add_le_add (B17.Classification.SeventeenEleven.Ear.Compound.Price.angle_sound ca pa left) (B17.Classification.SeventeenEleven.Ear.Compound.Price.angle_sound cb pb right))
  have atTheta (k : Fin 48) : (theta jump).get k=B17.Classification.SeventeenEleven.Ear.Compound.Price.angle jump (B17.Classification.SeventeenThreeEars.cell k) := by
    change (Vector.ofFn (fun j => B17.Classification.SeventeenEleven.Ear.Compound.Price.angle jump (B17.Classification.SeventeenThreeEars.cell j)))[k.val]=_
    exact Vector.getElem_ofFn k.isLt
  have wc : u≤1 ∧ -(debit two jump)≤u*min 0 (I.lo*J.lo/2*(1-u^2/6)-rate two) := by
    simpa only [atTheta,u,I,J] using grid two jump i j
  have top : (u:ℝ)≤1 := by exact_mod_cast wc.1
  have cube := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos limited 2) pos
  have slope : (1-(u:ℝ)^2/6)*t≤Real.sin t := by nlinarith only [cube,Real.sin_ge_sub_cube pos]
  have sine := Real.sin_nonneg_of_nonneg_of_le_pi pos (limited.trans (top.trans (by linarith only [Real.pi_gt_d2])))
  have ix : 0≤(I.lo:ℝ) := by exact_mod_cast pa.le
  have iy : 0≤(J.lo:ℝ) := by exact_mod_cast pb.le
  have prod := mul_le_mul left.1 right.1 iy (ix.trans left.1)
  have expense := mul_le_mul_of_nonneg_right prod sine
  have warped := mul_le_mul_of_nonneg_left slope (mul_nonneg ix iy)
  let k:ℝ:=(I.lo:ℝ)*(J.lo:ℝ)/2*(1-(u:ℝ)^2/6)-(rate two:ℝ)
  have price : -(debit two jump:ℝ)≤(u:ℝ)*min 0 k := by
    have cast := (Rat.cast_le (K:=ℝ)).2 wc.2
    simpa only [k,Rat.cast_mul,Rat.cast_div,Rat.cast_neg,Rat.cast_min,Rat.cast_zero,
      Rat.cast_sub,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using cast
  have mid := (mul_le_mul_of_nonpos_right limited (min_le_left 0 k)).trans
    (mul_le_mul_of_nonneg_left (min_le_right 0 k) pos)
  dsimp [k] at mid
  nlinarith only [price.trans mid,warped,expense]

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped
