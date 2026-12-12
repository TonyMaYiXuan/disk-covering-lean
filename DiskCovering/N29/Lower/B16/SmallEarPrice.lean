module

public import DiskCovering.N29.Lower.B17.ThreeEarsCells
meta import DiskCovering.N29.Lower.B17.ThreeEarsCells

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar.Price
open B18.Classification.Eighteen Exact.Interval B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain
open B17.Classification.SeventeenThreeEars (cell cover rows)
open scoped BigOperators

def rate : ℚ := 15
def ordinary : ℚ := -2959/1000
def triple : ℚ := -10165/1000

abbrev angles := B17.Classification.SeventeenThreeEars.cached
theorem cached_at (b) (i : Fin 48) : (angles b).get i=B17.Classification.SeventeenEleven.Ear.Compound.Price.angle b (cell i) :=
  B17.Classification.SeventeenThreeEars.cached_at b i
def feeAt (slope : ℚ) (b : Bool) (i j : Fin 48) :=
  let u:=(angles b).get i+(angles b).get j
  u*min 0 ((cell i).lo*(cell j).lo/2*(1-u^2/6)-slope)
abbrev fee := feeAt rate
def adjacent : Vector ℚ 48 := Vector.ofFn (fun i=>(List.finRange 48).foldl (fun a j=>min a (fee false i j)) 0)
theorem limits : ∀ (b : Bool) (i j : Fin 48),(angles b).get i+(angles b).get j≤1 := by native_decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem regular : ∀ i j : Fin 48,ordinary≤fee false i j ∧ adjacent.get i≤fee false i j ∧ adjacent.get j≤fee false i j := by native_decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem linked : ∀ i j : Fin 48,triple≤adjacent.get i+fee true i j+adjacent.get j := by native_decide
theorem budget : 37*(13/10:ℚ) < 12*ordinary+triple+rate*(2*(3141592/1000000)) := by
  norm_num [ordinary,triple,rate]

noncomputable section
theorem edge_at (price : ℚ) {b : Bool} {i j : Fin 48} {x y t : ℝ}
    (left : Contains (cell i) x) (right : Contains (cell j) y) (pos : 0≤t)
    (bound : t≤B17.Classification.SeventeenEleven.Ear.Compound.Price.turnLimit b x+B17.Classification.SeventeenEleven.Ear.Compound.Price.turnLimit b y) :
    (price:ℝ)*t+(feeAt price b i j:ℝ)≤x*y/2*Real.sin t := by
  obtain ⟨ca,pa⟩ := rows b i
  obtain ⟨cb,pb⟩ := rows b j
  let u := B17.Classification.SeventeenEleven.Ear.Compound.Price.angle b (cell i)+B17.Classification.SeventeenEleven.Ear.Compound.Price.angle b (cell j)
  have wc := limits b i j
  simp only [cached_at] at wc
  change u≤1 at wc
  have limited : t≤(u:ℝ) := bound.trans (by
    simpa [u] using add_le_add (B17.Classification.SeventeenEleven.Ear.Compound.Price.angle_sound ca pa left)
      (B17.Classification.SeventeenEleven.Ear.Compound.Price.angle_sound cb pb right))
  have top : (u:ℝ)≤1 := by exact_mod_cast wc
  have cube := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos limited 2) pos
  have slope : (1-(u:ℝ)^2/6)*t≤Real.sin t := by nlinarith only [cube,Real.sin_ge_sub_cube pos]
  have sine := Real.sin_nonneg_of_nonneg_of_le_pi pos (limited.trans (top.trans (by linarith only [Real.pi_gt_d2])))
  have ra : 0<((cell i).lo:ℝ) := by exact_mod_cast pa
  have rb : 0<((cell j).lo:ℝ) := by exact_mod_cast pb
  have product := mul_le_mul_of_nonneg_right (mul_le_mul left.1 right.1 rb.le (ra.le.trans left.1)) sine
  have val := mul_le_mul_of_nonneg_left slope (mul_nonneg ra.le rb.le)
  let m := ((cell i).lo:ℝ)*((cell j).lo:ℝ)/2*(1-(u:ℝ)^2/6)-(price:ℝ)
  have pr : (feeAt price b i j:ℝ)=(u:ℝ)*min 0 m := by simp [feeAt,u,m,cached_at]
  have paid : (u:ℝ)*min 0 m≤t*m := (mul_le_mul_of_nonpos_right limited (min_le_left 0 m)).trans
    (mul_le_mul_of_nonneg_left (min_le_right 0 m) pos)
  have cost := pr.le.trans paid
  dsimp only [m] at cost
  nlinarith only [cost,product,val]

theorem physical_edge {b : Bool} {i j : Fin 48} {x y t : ℝ}
    (left : Contains (cell i) x) (right : Contains (cell j) y) (pos : 0≤t)
    (bound : t≤B17.Classification.SeventeenEleven.Ear.Compound.Price.turnLimit b x+B17.Classification.SeventeenEleven.Ear.Compound.Price.turnLimit b y) :
    (rate:ℝ)*t+(fee b i j:ℝ)≤x*y/2*Real.sin t := edge_at rate left right pos bound

end
end DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar.Price
