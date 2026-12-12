module

public import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.Exact.Interval.InverseTrigUpper
public import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Exact.Interval.InverseTrigUpper
meta import DiskCovering.N29.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N29.Lower.Classification

open Exact.Interval.RationalTrig

private structure TaylorNumerators where
  term : Int
  sum : Int
  den : Int

private def taylorFactor (sine : Bool) (n : Nat) : Nat :=
  if sine then (2*n+2)*(2*n+3) else (2*n+1)*(2*n+2)

private theorem taylorFactor_pos (sine : Bool) (n : Nat) : 0 < taylorFactor sine n := by
  cases sine <;> simp only [taylorFactor, Bool.false_eq_true, ite_false, ite_true] <;> positivity

private def integerTaylor (sine : Bool) (x : ℚ) : Nat → TaylorNumerators
  | 0 => if sine then ⟨x.num,x.num,x.den⟩ else ⟨1,1,1⟩
  | n+1 =>
    let s := integerTaylor sine x n
    let factor : Int := (x.den : Int)^2 * (taylorFactor sine n : Int)
    let next := -s.term * x.num^2
    ⟨next, s.sum*factor+next, s.den*factor⟩

private theorem integerTaylor_den_pos (sine : Bool) (x : ℚ) (n : Nat) :
    0 < (integerTaylor sine x n).den := by
  induction n with
  | zero =>
    cases sine
    · change (0:Int) < 1
      decide
    · change (0:Int) < (x.den:Int)
      exact_mod_cast x.den_pos
  | succ n ih =>
    rw [integerTaylor]
    have hp : 0 < (x.den : Int) := by exact_mod_cast x.den_pos
    have hq : 0 < (taylorFactor sine n : Int) := by exact_mod_cast taylorFactor_pos sine n
    exact mul_pos ih (mul_pos (pow_pos hp _) hq)

private def viewTaylor (s : TaylorNumerators) : ℚ × ℚ :=
  ((s.term:ℚ) / (s.den:ℚ), (s.sum:ℚ) / (s.den:ℚ))

private theorem taylor_step (s : TaylorNumerators) (sine : Bool) (x : ℚ) (n : Nat)
    (hp : 0 < s.den) :
    let d : Int := (x.den : Int)^2 * (taylorFactor sine n : Int)
    let b := -s.term * x.num^2
    let term := -(viewTaylor s).1*x^2/(taylorFactor sine n:ℚ)
    viewTaylor ⟨b,s.sum*d+b,s.den*d⟩ = (term,(viewTaylor s).2+term) := by
  dsimp only [viewTaylor]
  have hd : (x.den:ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hs : (s.den:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hk : (taylorFactor sine n:ℚ) ≠ 0 := by exact_mod_cast (taylorFactor_pos sine n).ne'
  have hx : (x.num:ℚ) = x * (x.den:ℚ) := (div_eq_iff hd).mp x.num_div_den
  simp only [Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_add, hx]
  congr 1 <;> field_simp

private theorem integerSin_eq (x : ℚ) (n : Nat) :
    viewTaylor (integerTaylor true x n) = sinTaylorState x n := by
  induction n with
  | zero => simp only [integerTaylor, ite_true, viewTaylor, Int.cast_natCast, Rat.num_div_den, sinTaylorState]
  | succ n ih =>
    rw [integerTaylor, taylor_step _ _ _ _ (integerTaylor_den_pos true x n), ih]
    simp only [sinTaylorState, taylorFactor, ite_true, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]

private theorem integerCos_eq (x : ℚ) (n : Nat) :
    viewTaylor (integerTaylor false x n) = cosTaylorState x n := by
  induction n with
  | zero => simp [integerTaylor, viewTaylor, cosTaylorState]
  | succ n ih =>
    rw [integerTaylor, taylor_step _ _ _ _ (integerTaylor_den_pos false x n), ih]
    simp only [cosTaylorState, taylorFactor, Bool.false_eq_true, ite_false, Nat.cast_mul,
      Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]

private theorem nativeTaylor_eq (sine : Bool) (x : ℚ) (n : Nat) :
    Lower.NativeKernel.Trig.integerTaylor sine x.num x.den n =
      ((integerTaylor sine x n).term, (integerTaylor sine x n).sum, (integerTaylor sine x n).den) := by
  induction n with
  | zero =>
    cases sine <;> rfl
  | succ n ih =>
    simp only [Lower.NativeKernel.Trig.integerTaylor, integerTaylor, ih,
      Lower.NativeKernel.Trig.taylorFactor, taylorFactor, sq]

@[no_expose] def rationalSinFast (x : ℚ) : ℚ × ℚ :=
  let (_, sum, den) := Lower.NativeKernel.Trig.integerTaylor true x.num x.den 24
  let approx := (sum : ℚ) / (den : ℚ)
  (approx-radianError, approx+radianError)

@[no_expose] def rationalCosFast (x : ℚ) : ℚ × ℚ :=
  let (_, sum, den) := Lower.NativeKernel.Trig.integerTaylor false x.num x.den 24
  let approx := (sum : ℚ) / (den : ℚ)
  (approx-radianError, approx+radianError)

@[csimp] theorem sinRadianBounds_eq_integer : sinRadianBounds = rationalSinFast := by
  funext x
  simp only [sinRadianBounds, sinTaylor, rationalSinFast, nativeTaylor_eq, ← integerSin_eq, viewTaylor]

@[csimp] theorem cosRadianBounds_eq_integer : cosRadianBounds = rationalCosFast := by
  funext x
  simp only [cosRadianBounds, cosTaylor, rationalCosFast, nativeTaylor_eq, ← integerCos_eq, viewTaylor]

private theorem rat_abs_le_seven (x : ℚ) : |x| ≤ 7 ↔ x.num.natAbs ≤ 7 * x.den := by
  have hd : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast x.den_pos
  have habs : |(x.num : ℚ)| = (x.num.natAbs : ℚ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  conv_lhs => rw [← x.num_div_den]
  rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, habs]
  exact_mod_cast Iff.rfl

private theorem rat_le_sub_err_iff (lo : ℚ) (sum den : Int) (hden : 0 < den) :
    lo ≤ (sum : ℚ) / (den : ℚ) - radianError ↔
      (lo.num * Lower.NativeKernel.Trig.radianErrDen + (lo.den : Int)) * den ≤
        sum * ((lo.den : Int) * Lower.NativeKernel.Trig.radianErrDen) := by
  have hd : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden
  have hld : (0 : ℚ) < (lo.den : ℚ) := by exact_mod_cast lo.den_pos
  have herr : (0 : ℚ) < (Lower.NativeKernel.Trig.radianErrDen : ℚ) := by
    norm_num [Lower.NativeKernel.Trig.radianErrDen]
  have hre : radianError = 1 / (Lower.NativeKernel.Trig.radianErrDen : ℚ) := by
    norm_num [radianError, Lower.NativeKernel.Trig.radianErrDen]
  have hmul : (0 : ℚ) < (lo.den : ℚ) * (den : ℚ) * (Lower.NativeKernel.Trig.radianErrDen : ℚ) :=
    mul_pos (mul_pos hld hd) herr
  conv_lhs => rw [← lo.num_div_den, hre, ← mul_le_mul_iff_left₀ hmul]
  have lhs_eq : (lo.num : ℚ) / (lo.den : ℚ) * ((lo.den : ℚ) * (den : ℚ) *
      (Lower.NativeKernel.Trig.radianErrDen : ℚ)) =
      (lo.num : ℚ) * (Lower.NativeKernel.Trig.radianErrDen : ℚ) * (den : ℚ) := by
    field_simp
  have rhs_eq : ((sum : ℚ) / (den : ℚ) - 1 / (Lower.NativeKernel.Trig.radianErrDen : ℚ)) *
      ((lo.den : ℚ) * (den : ℚ) * (Lower.NativeKernel.Trig.radianErrDen : ℚ)) =
      (sum : ℚ) * ((lo.den : ℚ) * (Lower.NativeKernel.Trig.radianErrDen : ℚ)) -
        (lo.den : ℚ) * (den : ℚ) := by
    field_simp
  rw [lhs_eq, rhs_eq, le_sub_iff_add_le, ← add_mul]
  exact_mod_cast Iff.rfl

private theorem add_err_le_rat_iff (hi : ℚ) (sum den : Int) (hden : 0 < den) :
    (sum : ℚ) / (den : ℚ) + radianError ≤ hi ↔
      sum * ((hi.den : Int) * Lower.NativeKernel.Trig.radianErrDen) ≤
        (hi.num * Lower.NativeKernel.Trig.radianErrDen - (hi.den : Int)) * den := by
  have hd : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden
  have hhd : (0 : ℚ) < (hi.den : ℚ) := by exact_mod_cast hi.den_pos
  have herr : (0 : ℚ) < (Lower.NativeKernel.Trig.radianErrDen : ℚ) := by
    norm_num [Lower.NativeKernel.Trig.radianErrDen]
  have hre : radianError = 1 / (Lower.NativeKernel.Trig.radianErrDen : ℚ) := by
    norm_num [radianError, Lower.NativeKernel.Trig.radianErrDen]
  have hmul : (0 : ℚ) < (hi.den : ℚ) * (den : ℚ) * (Lower.NativeKernel.Trig.radianErrDen : ℚ) :=
    mul_pos (mul_pos hhd hd) herr
  conv_lhs => rw [← hi.num_div_den, hre, ← mul_le_mul_iff_left₀ hmul]
  have lhs_eq : ((sum : ℚ) / (den : ℚ) + 1 / (Lower.NativeKernel.Trig.radianErrDen : ℚ)) *
      ((hi.den : ℚ) * (den : ℚ) * (Lower.NativeKernel.Trig.radianErrDen : ℚ)) =
      (sum : ℚ) * ((hi.den : ℚ) * (Lower.NativeKernel.Trig.radianErrDen : ℚ)) +
        (hi.den : ℚ) * (den : ℚ) := by
    field_simp
  have rhs_eq : (hi.num : ℚ) / (hi.den : ℚ) * ((hi.den : ℚ) * (den : ℚ) *
      (Lower.NativeKernel.Trig.radianErrDen : ℚ)) =
      (hi.num : ℚ) * (Lower.NativeKernel.Trig.radianErrDen : ℚ) * (den : ℚ) := by
    field_simp
  rw [lhs_eq, rhs_eq, ← le_sub_iff_add_le, ← sub_mul]
  exact_mod_cast Iff.rfl

private theorem rat_one_le (x : ℚ) : (1 : ℚ) ≤ x ↔ (x.den : Int) ≤ x.num := by
  have hd : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast x.den_pos
  conv_lhs => rw [← x.num_div_den]
  rw [le_div_iff₀ hd, one_mul]
  exact_mod_cast Iff.rfl

private theorem rat_nonneg_iff (x : ℚ) : (0 : ℚ) ≤ x ↔ 0 ≤ x.num := by
  have hd : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast x.den_pos
  conv_lhs => rw [← x.num_div_den]
  rw [le_div_iff₀ hd, zero_mul]
  exact_mod_cast Iff.rfl

private theorem rat_le_three_halves (x : ℚ) : x ≤ 3 / 2 ↔ 2 * x.num ≤ 3 * (x.den : Int) := by
  have hd : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast x.den_pos
  conv_lhs => rw [← x.num_div_den]
  rw [div_le_div_iff₀ hd (by norm_num : (0 : ℚ) < 2), mul_comm (x.num : ℚ) 2]
  exact_mod_cast Iff.rfl

@[no_expose] def checkSinRadianFast (x lo hi : ℚ) : Bool :=
  Lower.NativeKernel.Trig.checkTaylorInt true x.num x.den lo.num lo.den hi.num hi.den

@[no_expose] def checkCosRadianFast (x lo hi : ℚ) : Bool :=
  Lower.NativeKernel.Trig.checkTaylorInt false x.num x.den lo.num lo.den hi.num hi.den

@[no_expose] def acosCheckFast (lower angle : ℚ) : Bool :=
  Lower.NativeKernel.Trig.acosCheckInt lower.num lower.den angle.num angle.den

@[no_expose] def asinCheckFast (upper angle : ℚ) : Bool :=
  Lower.NativeKernel.Trig.asinCheckInt upper.num upper.den angle.num angle.den

@[csimp] theorem checkSinRadian_eq_fast : checkSinRadian = checkSinRadianFast := by
  funext x lo hi
  apply Bool.eq_iff_iff.mpr
  unfold checkSinRadian checkSinRadianFast Lower.NativeKernel.Trig.checkTaylorInt
  rw [nativeTaylor_eq]
  simp only [sinRadianBounds, sinTaylor, ← integerSin_eq, viewTaylor, decide_eq_true_eq]
  have hden := integerTaylor_den_pos true x 24
  by_cases hx : x.num.natAbs ≤ 7 * x.den
  · rw [ite_eq_left hx, decide_eq_true_eq, rat_abs_le_seven,
      rat_le_sub_err_iff _ _ _ hden, add_err_le_rat_iff _ _ _ hden]
    simp only [hx, true_and]
  · rw [ite_eq_right hx, rat_abs_le_seven]
    simp only [hx, false_and, Bool.false_eq_true]

@[csimp] theorem checkCosRadian_eq_fast : checkCosRadian = checkCosRadianFast := by
  funext x lo hi
  apply Bool.eq_iff_iff.mpr
  unfold checkCosRadian checkCosRadianFast Lower.NativeKernel.Trig.checkTaylorInt
  rw [nativeTaylor_eq]
  simp only [cosRadianBounds, cosTaylor, ← integerCos_eq, viewTaylor, decide_eq_true_eq]
  have hden := integerTaylor_den_pos false x 24
  by_cases hx : x.num.natAbs ≤ 7 * x.den
  · rw [ite_eq_left hx, decide_eq_true_eq, rat_abs_le_seven,
      rat_le_sub_err_iff _ _ _ hden, add_err_le_rat_iff _ _ _ hden]
    simp only [hx, true_and]
  · rw [ite_eq_right hx, rat_abs_le_seven]
    simp only [hx, false_and, Bool.false_eq_true]

@[csimp] theorem acosCheck_eq_fast : Exact.Interval.InverseTrigUpper.acosCheck = acosCheckFast := by
  funext lower angle
  unfold Exact.Interval.InverseTrigUpper.acosCheck acosCheckFast
    Lower.NativeKernel.Trig.acosCheckInt
  have hneg1 : (-1 : ℚ).num = -1 ∧ (-1 : ℚ).den = 1 := by decide
  rw [checkCosRadian_eq_fast]
  unfold checkCosRadianFast
  rw [hneg1.1, hneg1.2]
  by_cases hl : (1 : ℚ) ≤ lower
  · have hl' : (lower.den : Int) ≤ lower.num := (rat_one_le lower).mp hl
    rw [ite_eq_left hl, ite_eq_left hl']
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, rat_nonneg_iff]
  · have hl' : ¬((lower.den : Int) ≤ lower.num) := fun h => hl ((rat_one_le lower).mpr h)
    rw [ite_eq_right hl, ite_eq_right hl']
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, rat_nonneg_iff, rat_le_three_halves]

@[csimp] theorem asinCheck_eq_fast : Exact.Interval.InverseTrigUpper.asinCheck = asinCheckFast := by
  funext upper angle
  unfold Exact.Interval.InverseTrigUpper.asinCheck asinCheckFast
    Lower.NativeKernel.Trig.asinCheckInt
  have hone : (1 : ℚ).num = 1 ∧ (1 : ℚ).den = 1 := by decide
  rw [checkSinRadian_eq_fast]
  unfold checkSinRadianFast
  rw [hone.1, hone.2]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, rat_nonneg_iff, rat_le_three_halves]

end DiskCovering.N29.Lower.Classification
