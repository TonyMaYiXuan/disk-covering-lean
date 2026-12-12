module

public import DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass
meta import DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices
open DiskCovering.N30.Lower.B17.OneDeep DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass

def rings : List OneDeep.Eleven.Scalar.Ring := [
  (27/10,16919/1000000), (11/4,11199/200000), (29/10,136431/1000000), (31/10,80607/1000000), (33/10,8739/500000), (67/20,18573/500000)]

def withOwner : List OneDeep.Eleven.Scalar.Ring := (OneDeep.Eleven.Scalar.Q,1)::rings

theorem empty_checked : OneDeep.Eleven.Scalar.check withOwner (2203/10000) 7
    (OneDeep.Eleven.Scalar.Q-1) OneDeep.Eleven.Scalar.Q = true := by native_decide

def eligible : ℕ → ℕ → ℕ → Bool
  | 0, 0, 1 => true
  | 0, 0, 2 => true
  | 0, 1, 0 => true
  | 0, 1, 1 => true
  | 0, 1, 2 => true
  | 1, 0, 0 => true
  | 1, 0, 1 => true
  | 1, 0, 2 => true
  | 1, 1, 1 => true
  | 1, 1, 2 => true
  | 2, 0, 0 => true
  | 2, 0, 1 => true
  | 2, 0, 2 => true
  | 2, 1, 1 => true
  | 0, 2, 2 => true
  | 0, 0, 3 => true
  | 0, 0, 4 => true
  | 0, 1, 3 => true
  | 1, 0, 3 => true
  | _, _, _ => false

theorem recognized {a b c : ℕ} (ha : a≤2) (hb : b≤1) (hc : c≤2)
    (pos : 0<a+b+c) (width : a+b+c≤4) (join : 0<a → 0<b → 0<c) :
    eligible a b c = true := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> first | rfl | omega

def theta : ℕ → ℕ → ℕ → ℚ
  | 0, 0, 2 => 33609/1000000
  | 0, 1, 1 => 32531/1000000
  | 0, 1, 2 => 39429/1000000
  | 1, 0, 2 => 89049/1000000
  | 1, 1, 1 => 16369/250000
  | 1, 1, 2 => 144949/1000000
  | 2, 0, 1 => 14351/200000
  | 2, 0, 2 => 57289/1000000
  | 2, 1, 1 => 41993/250000
  | 0, 2, 2 => 144949/1000000
  | 0, 0, 3 => 41993/250000
  | 0, 0, 4 => 41993/250000
  | 0, 1, 3 => 144949/1000000
  | 1, 0, 3 => 89049/1000000
  | _, _, _ => 0

theorem theta_range (a b c : ℕ) :
    ((theta a b c : ℚ) : ℝ) ∈ Set.Icc (0:ℝ) DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.w := by
  unfold theta
  split <;> norm_num [DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.w]

def eta : ℕ → ℕ → ℕ → ℚ
  | 1, 0, 1 => 10537/1000000
  | 1, 0, 2 => 7549/100000
  | 1, 1, 1 => 53443/1000000
  | 2, 0, 0 => 14003/500000
  | 2, 0, 1 => 7281/100000
  | 2, 0, 2 => 71293/1000000
  | 2, 1, 1 => 38429/1000000
  | 0, 0, 3 => 38429/1000000
  | 0, 0, 4 => 38429/1000000
  | 1, 0, 3 => 7549/100000
  | _, _, _ => 0

theorem eta_range (a b c : ℕ) :
    ((eta a b c : ℚ) : ℝ) ∈ Set.Icc (0:ℝ) DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.mu := by
  unfold eta
  split <;> norm_num [DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.mu]

theorem rings_eq (t : ℝ) : OneDeep.Eleven.Scalar.amount rings t=phi t := by
  simp [OneDeep.Eleven.Scalar.amount,rings,phi,radii,weight,Fin.sum_univ_succ]

theorem owner_eq (t : ℝ) : OneDeep.Eleven.Scalar.amount withOwner t =
    OneDeep.Eleven.beta OneDeep.Eleven.Scalar.Q t+phi t := by
  change ((1 : ℚ) : ℝ)*OneDeep.Eleven.beta OneDeep.Eleven.Scalar.Q t+OneDeep.Eleven.Scalar.amount rings t=_
  rw [rings_eq, Rat.cast_one, one_mul]

end DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices
