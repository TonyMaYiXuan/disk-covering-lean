module

public import DiskCovering.N29.Lower.B15.DoubleData
public import DiskCovering.N29.Lower.B15.DoubleAngle
public import DiskCovering.N29.Lower.Classification.SharpShellData
meta import DiskCovering.N29.Lower.B15.DoubleData
meta import DiskCovering.N29.Lower.B15.DoubleAngle
meta import DiskCovering.N29.Lower.Classification.SharpShellData

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenDouble
open Geometry.Basic (length)
open Exact.Interval Geometry.Circle.HarmonicCapTree DiskCovering.N29.Lower.Classification.SharpShell DiskCovering.N29.Lower.Classification.TenInnerRadial
open scoped BigOperators

def g : ℚ := 17277/1000
def p : ℚ := 25595/1000
def singleFee : ℚ := 3106/1000
def jointFee : ℚ := 6036/1000
def dual (j : Fin 64) : ℚ := (coupons.get j:ℚ)/256
def band (j : Fin 64) : Bounds := ⟨scale-1+(j.val:ℚ)/64,scale-1+(j.val+1:ℚ)/64⟩
def ratio (V : Bounds) := 2*scale/(DiskCovering.N29.Lower.Classification.ShellPrice.q*V.lo)
def ceiling (V : Bounds) := proposeAngle (lowerRoot (1-(ratio V)^2))

def price (L c : ℚ) : Price := ⟨(g-L)/p,2/p,footCap+(jointFee-L*c)/p⟩
def single : Price := ⟨g/(2*p),1/p,footCap+singleFee/p⟩
def ok (L : ℚ) (V A : Bounds) :=
  refined.good (price L (ceiling V)) V A &&
    (decide (0<V.lo) && Exact.Interval.InverseTrigUpper.asinCheck (ratio V) (ceiling V))

def run (L : ℚ) (V A : Bounds) : Nat→Bool
  | 0 => ok L V A
  | f+1 => ok L V A || (if A.hi-A.lo<V.hi-V.lo then
      run L (leftHalf V) A f && run L (rightHalf V) A f else
      run L V (leftHalf A) f && run L V (rightHalf A) f)

theorem dualBounds : ∀ j,0≤dual j ∧ dual j≤g := by native_decide

noncomputable section
def cone (v : ℝ) := Real.arcsin (2/max ((DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*v/(scale:ℝ)) 1)
def Joint (L : ℚ) (x v δ : ℝ) := (p:ℝ)*beta scale v+((g:ℝ)-L)*δ-
    x^2*Real.sin δ+(L:ℝ)*cone v≤(p:ℝ)*footCap+jointFee

theorem cone_eq {n : ℕ} (d : Fin n→Point) (j : Fin n) :
    cone (DiskCovering.N29.Lower.Classification.EightPrice.radialAt scale d j)=DiskCovering.N29.Lower.B15.Classification.FifteenTurns.cone d j := by
  have eq : (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*((scale:ℝ)*length (d j))/(scale:ℝ)=(DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*length (d j) := by
    norm_num [scale,DiskCovering.N29.Lower.Classification.ShellPrice.q];ring
  simp only [cone,DiskCovering.N29.Lower.Classification.EightPrice.radialAt,DiskCovering.N29.Lower.B15.Classification.FifteenTurns.cone,DiskCovering.N29.Lower.Classification.ShellCone.scaled,eq]

theorem cone_cap (V : Bounds) {v : ℝ} (positive : 0<V.lo) (hv : Contains V v)
    (check : Exact.Interval.InverseTrigUpper.asinCheck (ratio V) (ceiling V)=true) : cone v≤(ceiling V:ℝ) := by
  apply Exact.Interval.InverseTrigUpper.asin_sound check
  have lo : 0<(V.lo:ℝ) := by exact_mod_cast positive
  have base : (0:ℝ)<DiskCovering.N29.Lower.Classification.ShellPrice.q := by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q]
  have scalePos : (0:ℝ)<scale := by norm_num [scale]
  have denom : (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*V.lo/scale≤max ((DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*v/scale) 1 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv.1 base.le) scalePos.le).trans (le_max_left _ _)
  have h := div_le_div_of_nonneg_left (show (0:ℝ)≤2 by norm_num) (div_pos (mul_pos base lo) scalePos) denom
  change 2/max ((DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*v/scale) 1≤_
  refine h.trans_eq ?_
  unfold ratio;push_cast
  field_simp [base.ne',scalePos.ne',lo.ne']

theorem leaf {L : ℚ} (lo : 0≤L) (hi : L≤g) {V A : Bounds} {x W v δ : ℝ}
    (h : ok L V A=true) (hv : Contains V v) (ha : Contains A δ) (F : Face x W v δ) : Joint L x v δ := by
  obtain ⟨pay,checks⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨pos,asin⟩ := Bool.and_eq_true_iff.mp checks
  have gl : 0≤(price L (ceiling V)).angular := div_nonneg (sub_nonneg.mpr hi) (by norm_num [p])
  have bill := refined.good_sound refined_sound gl (by norm_num [price,p]) pay hv ha F
  have cut := mul_le_mul_of_nonneg_left (cone_cap V (of_decide_eq_true pos) hv asin)
    (by exact_mod_cast lo : (0:ℝ)≤L)
  unfold Charge at bill
  unfold Joint
  norm_num [price,g,p,jointFee] at bill ⊢
  linarith only [bill,cut]

theorem run_sound {L : ℚ} (lo : 0≤L) (hi : L≤g) {V A : Bounds} {x W v δ : ℝ}
    (fuel : Nat) (check : run L V A fuel=true) (hv : Contains V v) (ha : Contains A δ)
    (F : Face x W v δ) : Joint L x v δ := by
  induction fuel generalizing V A with
  | zero => exact leaf lo hi check hv ha F
  | succ f ih =>
    rcases Bool.or_eq_true_iff.mp check with h|sub
    · exact leaf lo hi h hv ha F
    · split at sub
      · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp sub
        rcases midpoint_cases hv with a|a
        · exact ih l a ha
        · exact ih r a ha
      · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp sub
        rcases midpoint_cases ha with a|a
        · exact ih l hv a
        · exact ih r hv a

end
end DiskCovering.N29.Lower.B15.Classification.FifteenDouble
