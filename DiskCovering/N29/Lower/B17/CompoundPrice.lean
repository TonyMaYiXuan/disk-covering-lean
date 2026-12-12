module

public import DiskCovering.N29.Lower.B17.K11.EarCount
meta import DiskCovering.N29.Lower.B17.K11.EarCount

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price
open K11.Classification.SeventeenEleven (bound w)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Exact.Interval Geometry.Circle.HarmonicCapTree DiskCovering.N29.Lower.Classification.TenInnerRadial K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain
open scoped Classical
def rate : ℚ := 81/5
def charge (jump : Bool) : ℚ := if jump then -49/10 else -347/100
def bond {α : Type*} [Field α] [LinearOrder α] (x : α) := max 0 (2*(77/20-x))
def shift (jump : Bool) (A B : Bounds) := if jump then bond A.hi+bond B.hi else -bond A.lo
def test (jump : Bool) (A B : Bounds) :=
  let u := angle jump A+angle jump B
  good jump A && good jump B && decide (0<A.lo ∧ 0<B.lo ∧ 0≤u ∧ u≤1 ∧
    charge jump≤u*min 0 (A.lo*B.lo/2*(1-u^2/6)-rate)+shift jump A B)
def run (jump flip : Bool) (A B : Bounds) : ℕ→Bool
  | 0 => test jump A B
  | k+1 => test jump A B || (if flip then
      run jump false A (leftHalf B) k && run jump false A (rightHalf B) k
    else run jump true (leftHalf A) B k && run jump true (rightHalf A) B k)

theorem ordinary : run false false ownerRange ownerRange 13=true := by native_decide
theorem crossing : run true false ownerRange ownerRange 10=true := by native_decide

noncomputable section
def signedBond (jump : Bool) (x y : ℝ) := if jump then bond x+bond y else -bond x

private theorem test_sound {jump : Bool} {A B : Bounds} {x y t : ℝ} (ck : test jump A B=true)
    (left : Contains A x) (right : Contains B y) (pos : 0≤t) (bound : t≤turnLimit jump x+turnLimit jump y) :
    (rate:ℝ)*t+(charge jump:ℝ)≤x*y/2*Real.sin t+signedBond jump x y := by
  obtain ⟨ab,num⟩ := Bool.and_eq_true_iff.mp ck
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
  obtain ⟨pa,pb,un,um,pr⟩ := of_decide_eq_true num
  let u := angle jump A+angle jump B
  have limited : t≤(u:ℝ) := bound.trans (by simpa [u] using add_le_add (angle_sound a pa left) (angle_sound b pb right))
  have top : (u:ℝ)≤1 := by exact_mod_cast um
  have low : 0≤(u:ℝ) := pos.trans limited
  have square := pow_le_pow_left₀ pos limited 2
  have cube := mul_le_mul_of_nonneg_right square pos
  have slope : (1-(u:ℝ)^2/6)*t≤Real.sin t := by nlinarith only [cube,Real.sin_ge_sub_cube pos]
  have sine : 0≤Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi pos (limited.trans (top.trans (by linarith only [Real.pi_gt_d2])))
  have ra : 0<(A.lo:ℝ) := by exact_mod_cast pa
  have rb : 0<(B.lo:ℝ) := by exact_mod_cast pb
  have prod := mul_le_mul left.1 right.1 rb.le (ra.le.trans left.1)
  have fee := mul_le_mul_of_nonneg_right prod sine
  have val := mul_le_mul_of_nonneg_left slope (mul_nonneg ra.le rb.le)
  let k := (A.lo:ℝ)*(B.lo:ℝ)/2*(1-(u:ℝ)^2/6)-(rate:ℝ)
  have price : (charge jump:ℝ)≤(u:ℝ)*min 0 k+(shift jump A B:ℝ) := by
    have h := (Rat.cast_le (K:=ℝ)).2 pr
    simpa only [u,k,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,
      Rat.cast_min,Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat] using h
  have paid : (u:ℝ)*min 0 k≤t*k := (mul_le_mul_of_nonpos_right limited (min_le_left 0 k)).trans
    (mul_le_mul_of_nonneg_left (min_le_right 0 k) pos)
  have mono {v w : ℝ} (h : v≤w) : bond w≤bond v := max_le_max_left _ (by linarith)
  have cast (v : ℚ) : ((bond v:ℚ):ℝ)=bond (v:ℝ) := by simp [bond]
  have credit : (shift jump A B:ℝ)≤signedBond jump x y := by
    cases jump <;> simp only [shift,signedBond,ite_true,ite_false,Bool.false_eq_true,Rat.cast_neg,Rat.cast_add,cast]
    · have h := neg_le_neg (mono left.1)
      exact h
    · have h := add_le_add (mono left.2) (mono right.2)
      exact h
  dsimp only [k] at paid
  nlinarith only [paid,credit,price,fee,val]

theorem sound {jump flip : Bool} {A B : Bounds} {x y t : ℝ} (k : ℕ) (ck : run jump flip A B k=true)
    (left : Contains A x) (right : Contains B y) (pos : 0≤t) (bound : t≤turnLimit jump x+turnLimit jump y) :
    (rate:ℝ)*t+(charge jump:ℝ)≤x*y/2*Real.sin t+signedBond jump x y := by
  induction k generalizing A B flip with
  | zero => exact test_sound ck left right pos bound
  | succ k ih =>
    rcases Bool.or_eq_true_iff.mp ck with yes|no
    · exact test_sound yes left right pos bound
    cases flip
    · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp no
      rcases midpoint_cases left with h|h
      · exact ih l h right
      · exact ih r h right
    · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp no
      rcases midpoint_cases right with h|h
      · exact ih l left h
      · exact ih r left h

theorem edge {jump : Bool} {x y t : ℝ} (left : Contains ownerRange x) (right : Contains ownerRange y)
    (pos : 0≤t) (bound : t≤turnLimit jump x+turnLimit jump y) :
    (rate:ℝ)*t+(charge jump:ℝ)≤x*y/2*Real.sin t+signedBond jump x y := by
  cases jump
  · exact sound 13 ordinary left right pos bound
  · exact sound 10 crossing left right pos bound

end
end DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price
