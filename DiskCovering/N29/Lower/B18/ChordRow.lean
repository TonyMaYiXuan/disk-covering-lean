module

public import DiskCovering.N29.Lower.Classification.TenInnerReplay

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord
open Exact.Interval Geometry.Circle.HarmonicCapTree DiskCovering.N29.Lower.Classification.TenInnerRadial

def q : ℚ := 3609/800
def coeff : ℚ := 43/100
def intercept : ℚ := 1481/2000

inductive Tree | leaf (half : ℚ) | split (left right : Tree) deriving Repr

def Tree.check (a : ℚ) (T : Bounds) : Tree → Bool
  | .leaf h =>
    let row := angleRow T q
    row.check T q && Exact.Interval.InverseTrigUpper.asinCheck (1/(T.lo-1)) h &&
      decide (2 < T.lo ∧ row.upper ≤ a ∧ 2*h + coeff*row.upper ≤ intercept + coeff*a)
  | .split l r => l.check a (leftHalf T) && r.check a (rightHalf T)

theorem Tree.sound (tree : Tree) {T : Bounds} {a : ℚ} (h : tree.check a T=true)
    {t : ℝ} (ht : Contains T t) :
    beta q t≤(a : ℝ) ∧ 2*Real.arcsin (1/(t-1)) ≤ (intercept : ℝ)+(coeff : ℝ)*((a : ℝ)-beta q t) := by
  induction tree generalizing T with
  | leaf half =>
    obtain ⟨both,price⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨foot,step⟩ := Bool.and_eq_true_iff.mp both
    have bounds : 2 < T.lo ∧ (angleRow T q).upper ≤ a ∧
        2*half + coeff*(angleRow T q).upper ≤ intercept + coeff*a :=
      of_decide_eq_true price
    obtain ⟨lo,amax,hpay⟩ := bounds
    have low : (2:ℝ)<T.lo := by exact_mod_cast lo
    have hb := (angleRow T q).sound foot ht
    have ha := Exact.Interval.InverseTrigUpper.asin_sound step (x:=1/(t-1)) (by
      push_cast
      exact one_div_le_one_div_of_le (by linarith) (by linarith [ht.1]))
    have hm : ((angleRow T q).upper : ℝ)≤a := by exact_mod_cast amax
    have hp : 2*(half:ℝ)+(coeff:ℝ)*(angleRow T q).upper≤(intercept:ℝ)+(coeff:ℝ)*a := by
      exact_mod_cast hpay
    refine ⟨hb.trans hm,?_⟩
    norm_num [coeff, one_div] at ha hp ⊢
    linarith only [ha, hb, hp]
  | split l r il ir =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    rcases midpoint_cases ht with hl' | hr'
    · exact il hl hl'
    · exact ir hr hr'

end DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord
