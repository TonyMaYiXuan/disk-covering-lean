module

public import DiskCovering.N29.Lower.Classification.EightShellParameters
public import DiskCovering.N29.Lower.Classification.TenInnerReplay
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
meta import DiskCovering.N29.Lower.Classification.EightShellParameters
meta import DiskCovering.N29.Lower.Classification.TenInnerReplay

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.EightPrice
open Exact.Interval Geometry.Circle.HarmonicCapTree DiskCovering.N29.Lower.Classification.TenInnerRadial
noncomputable section

/-- x is the geometric mean of the two real shell radii, W the radial
distance of the *single* exterior face witness and v that of its owner. -/
def Face (x W v δ : ℝ) : Prop :=
  0 ≤ x ∧ v-1 ≤ W ∧
    (x-W*Real.cos (δ/2))^2+(W*Real.sin (δ/2))^2 ≤ 1

structure Price where
  angular : ℚ
  area : ℚ
  ceiling : ℚ

def originalPrice : Price := ⟨gain,eta,cap⟩

def Price.Charge (P : Price) (x v δ : ℝ) : Prop :=
  beta q v + (P.angular:ℝ)*δ - (P.area:ℝ)/2*x^2*Real.sin δ < (P.ceiling:ℝ)

abbrev Charge := originalPrice.Charge

end

def sinLow (a : ℚ) := a-a^3/6
def cosLow (b : ℚ) := 1-b^2/2

def allowed (V A : Bounds) : Bool := decide
  (1 ≤ V.lo ∧ 0 ≤ A.lo ∧ A.lo ≤ A.hi ∧ A.hi ≤ 1 ∧
   0 ≤ sinLow (A.lo/2) ∧ 0 ≤ cosLow (A.hi/2) ∧ 0 ≤ sinLow A.lo)

def remainder (V A : Bounds) := 1-((V.lo-1)*sinLow (A.lo/2))^2
def rootUp (V A : Bounds) := lowerRoot (remainder V A) + 1/rootScale
def xmin (V A : Bounds) := max 0 ((V.lo-1)*cosLow (A.hi/2)-rootUp V A)

def paid (P : Price) (V A : Bounds) : Bool :=
  let row := angleRow V q
  decide (0 ≤ rootUp V A ∧ remainder V A ≤ (rootUp V A)^2 ∧
    row.upper+P.angular*A.hi-P.area/2*(xmin V A)^2*sinLow A.lo < P.ceiling) && row.check V q

def good (P : Price) (V A : Bounds) : Bool :=
  allowed V A && (decide (remainder V A < 0) || paid P V A)

def run (P : Price) (V A : Bounds) : Nat → Bool
  | 0 => good P V A
  | k+1 => good P V A || (if A.hi-A.lo < V.hi-V.lo then
        run P (leftHalf V) A k && run P (rightHalf V) A k
      else run P V (leftHalf A) k && run P V (rightHalf A) k)

private theorem sin_bound {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ 1) :
    a-a^3/6 ≤ Real.sin t :=
  (Real.sin_ge_sub_cube ha).trans (Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three]) hat)

theorem good_sound {P : Price} (hg : 0 ≤ P.angular) (hη : 0 ≤ P.area) {V A : Bounds} {x W v δ : ℝ} (check : good P V A=true)
    (hv : Contains V v) (ha : Contains A δ) (F : Face x W v δ) : P.Charge x v δ := by
  obtain ⟨valid,branch⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨lo,a0,_,a1,s0,c0,m0⟩ := of_decide_eq_true valid
  let L : ℝ := (V.lo:ℝ)-1
  let S : ℝ := sinLow (A.lo/2)
  let C : ℝ := cosLow (A.hi/2)
  let B : ℝ := sinLow A.lo
  have hL : 0 ≤ L := by dsimp [L]; exact sub_nonneg.mpr (by exact_mod_cast lo)
  have hS : 0 ≤ S := Rat.cast_nonneg.mpr s0
  have hC : 0 ≤ C := Rat.cast_nonneg.mpr c0
  have hB : 0 ≤ B := Rat.cast_nonneg.mpr m0
  have ha0 : 0 ≤ (A.lo:ℝ) := by exact_mod_cast a0
  have ha1 : (A.hi:ℝ) ≤ 1 := by exact_mod_cast a1
  have sd : 0 ≤ δ := ha0.trans ha.1
  have hW : L ≤ W := (sub_le_sub_right hv.1 1).trans F.2.1
  have hs : S ≤ Real.sin (δ/2) := by
    dsimp [S,sinLow]
    push_cast
    exact sin_bound (by linarith) (by linarith [ha.1]) (by linarith [ha.2])
  have hc : C ≤ Real.cos (δ/2) := by
    dsimp [C,cosLow]
    push_cast
    have h2 := pow_le_pow_left₀ (by linarith : 0 ≤ δ/2)
      (by linarith [ha.2] : δ/2 ≤ (A.hi:ℝ)/2) 2
    linarith only [h2,Real.one_sub_sq_div_two_le_cos (x:=δ/2)]
  have hb : B ≤ Real.sin δ := by
    dsimp [B,sinLow]
    push_cast
    exact sin_bound ha0 ha.1 (ha.2.trans ha1)
  have hsW := mul_le_mul hW hs hS (hL.trans hW)
  have hcW := mul_le_mul hW hc hC (hL.trans hW)
  have sq := pow_le_pow_left₀ (mul_nonneg hL hS) hsW 2
  have rem : (remainder V A:ℝ) = 1-(L*S)^2 := by simp [remainder,L,S]
  have dist : (x-W*Real.cos (δ/2))^2 ≤ (remainder V A:ℝ) := by
    rw [rem]
    linarith only [sq,F.2.2]
  rcases Bool.or_eq_true_iff.mp branch with empty | ok
  · have neg : (remainder V A:ℝ) < 0 := by exact_mod_cast (of_decide_eq_true empty)
    linarith [sq_nonneg (x-W*Real.cos (δ/2))]
  obtain ⟨hc',angle⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨up0,re,price⟩ := of_decide_eq_true hc'
  let U : ℝ := rootUp V A
  have hU : 0 ≤ U := Rat.cast_nonneg.mpr up0
  have hU2 : (remainder V A:ℝ) ≤ U^2 := by
    simpa only [U, Rat.cast_pow] using (Rat.cast_le (K := ℝ)).mpr re
  have hdist : |x-W*Real.cos (δ/2)| ≤ U :=
    (abs_le_of_sq_le_sq (dist.trans hU2) hU)
  have hlow : (xmin V A:ℝ) ≤ x := by
    have h := (_root_.abs_le.mp hdist).1
    dsimp [xmin]
    push_cast
    exact max_le F.1 (by change L*C-U ≤ x; linarith only [h,hcW])
  have hx0 : 0 ≤ (xmin V A:ℝ) := by exact_mod_cast (le_max_left (0:ℚ) _)
  have harea := mul_le_mul (pow_le_pow_left₀ hx0 hlow 2) hb hB (sq_nonneg x)
  have hprice : ((angleRow V q).upper:ℝ)+(P.angular:ℝ)*A.hi-(P.area:ℝ)/2*(xmin V A:ℝ)^2*B < (P.ceiling:ℝ) := by
    simpa only [B, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
      Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr price
  have hangle := (angleRow V q).sound angle hv
  have htime := mul_le_mul_of_nonneg_left ha.2 (by exact_mod_cast hg : 0 ≤ (P.angular:ℝ))
  have hweight : 0 ≤ (P.area:ℝ)/2 := div_nonneg (Rat.cast_nonneg.mpr hη) (by norm_num)
  have hpaid := mul_le_mul_of_nonneg_left harea hweight
  unfold Price.Charge
  linarith only [hprice,hangle,htime,hpaid]

theorem run_sound {P : Price} (hg : 0 ≤ P.angular) (hη : 0 ≤ P.area) {V A : Bounds} {x W v δ : ℝ} (fuel : Nat)
    (ck : run P V A fuel=true) (hv : Contains V v) (ha : Contains A δ)
    (F : Face x W v δ) : P.Charge x v δ := by
  induction fuel generalizing V A with
  | zero => exact good_sound hg hη ck hv ha F
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp ck with done | step
    · exact good_sound hg hη done hv ha F
    · split at step
      · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp step
        rcases midpoint_cases hv with h | h
        · exact ih l h ha
        · exact ih r h ha
      · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp step
        rcases midpoint_cases ha with h | h
        · exact ih l hv h
        · exact ih r hv h

def vDomain : Bounds := ⟨q-1,q⟩
def dDomain : Bounds := ⟨0,41/50⟩

theorem checked_price : run originalPrice vDomain dDomain 24 = true := by native_decide

theorem per_edge {x W v δ : ℝ} (hv : (q:ℝ)-1 ≤ v ∧ v ≤ q)
    (hd : 0 ≤ δ ∧ δ ≤ 41/50) (hf : Face x W v δ) : Charge x v δ :=
  run_sound (by norm_num [originalPrice,gain]) (by norm_num [originalPrice,eta]) 24 checked_price (by simpa [vDomain,Contains] using hv)
    (by simpa [dDomain,Contains] using hd) hf

end DiskCovering.N29.Lower.Classification.EightPrice
