module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace DiskCovering.Exact.Interval.RationalTrig

open Finset

/-- A rational centre for π, fixed by Mathlib's adjacent 20-decimal bounds. -/
def piApprox : ℚ := 3141592653589793238465 / 10^21

private def sinTaylorTerm (x : ℚ) (k : ℕ) : ℚ :=
  (-1 : ℚ)^k * x^(2*k+1) / (Nat.factorial (2*k+1) : ℚ)

private def cosTaylorTerm (x : ℚ) (k : ℕ) : ℚ :=
  (-1 : ℚ)^k * x^(2*k) / (Nat.factorial (2*k) : ℚ)

private theorem sinTaylorTerm_succ (x : ℚ) (k : ℕ) :
    sinTaylorTerm x (k+1) =
      -sinTaylorTerm x k * x^2 / ((2*k+2)*(2*k+3)) := by
  unfold sinTaylorTerm
  have he : 2*(k+1)+1 = (2*k+1)+2 := by omega
  rw [he, pow_succ, pow_add, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hf : (↑(Nat.factorial (2*k+1)) : ℚ) ≠ 0 := by positivity
  have h1 : (↑(2*k+2 : ℕ) : ℚ) ≠ 0 := by positivity
  have h2 : (↑(2*k+3 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp [hf, h1, h2]
  ring

private theorem cosTaylorTerm_succ (x : ℚ) (k : ℕ) :
    cosTaylorTerm x (k+1) =
      -cosTaylorTerm x k * x^2 / ((2*k+1)*(2*k+2)) := by
  unfold cosTaylorTerm
  have he : 2*(k+1) = (2*k)+2 := by omega
  rw [he, pow_succ, pow_add, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hf : (↑(Nat.factorial (2*k)) : ℚ) ≠ 0 := by positivity
  have h1 : (↑(2*k+1 : ℕ) : ℚ) ≠ 0 := by positivity
  have h2 : (↑(2*k+2 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp [hf, h1, h2]
  ring

def sinTaylorState (x : ℚ) : ℕ → ℚ × ℚ
  | 0 => (x, x)
  | n+1 =>
      let prev := sinTaylorState x n
      let next := -prev.1 * x^2 / ((2*n+2)*(2*n+3))
      (next, prev.2 + next)

def cosTaylorState (x : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 1)
  | n+1 =>
      let prev := cosTaylorState x n
      let next := -prev.1 * x^2 / ((2*n+1)*(2*n+2))
      (next, prev.2 + next)

private theorem sinTaylorState_spec (x : ℚ) (n : ℕ) :
    sinTaylorState x n =
      (sinTaylorTerm x n, ∑ k ∈ Finset.range (n+1), sinTaylorTerm x k) := by
  induction n with
  | zero => simp [sinTaylorState, sinTaylorTerm]
  | succ n ih =>
      rw [sinTaylorState, ih, sinTaylorTerm_succ]
      conv_rhs => rw [show n+1+1 = (n+1)+1 by omega, Finset.sum_range_succ]
      simp only [sinTaylorTerm_succ]

private theorem cosTaylorState_spec (x : ℚ) (n : ℕ) :
    cosTaylorState x n =
      (cosTaylorTerm x n, ∑ k ∈ Finset.range (n+1), cosTaylorTerm x k) := by
  induction n with
  | zero => simp [cosTaylorState, cosTaylorTerm]
  | succ n ih =>
      rw [cosTaylorState, ih, cosTaylorTerm_succ]
      conv_rhs => rw [show n+1+1 = (n+1)+1 by omega, Finset.sum_range_succ]
      simp only [cosTaylorTerm_succ]

/-- The same 25 sine and cosine Taylor terms, evaluated by an exact recurrence. -/
def sinTaylor (x : ℚ) : ℚ := (sinTaylorState x 24).2

def cosTaylor (x : ℚ) : ℚ := (cosTaylorState x 24).2

private theorem sinTaylor_eq_sum (x : ℚ) :
    sinTaylor x = ∑ k ∈ Finset.range 25, sinTaylorTerm x k := by
  simpa [sinTaylor] using congrArg Prod.snd (sinTaylorState_spec x 24)

private theorem cosTaylor_eq_sum (x : ℚ) :
    cosTaylor x = ∑ k ∈ Finset.range 25, cosTaylorTerm x k := by
  simpa [cosTaylor] using congrArg Prod.snd (cosTaylorState_spec x 24)

def sinTurnCenter (u : ℚ) : ℚ := sinTaylor (2 * piApprox * u)
def cosTurnCenter (u : ℚ) : ℚ := cosTaylor (2 * piApprox * u)

/-- Outward error allowance: π-centre error plus the Taylor remainder. -/
def turnError (u : ℚ) : ℚ :=
  u / 100000000000000000000 + 1 / 1000000000000000000000

def sinTurnBounds (u : ℚ) : ℚ × ℚ :=
  (sinTurnCenter u - turnError u, sinTurnCenter u + turnError u)

def cosTurnBounds (u : ℚ) : ℚ × ℚ :=
  (cosTurnCenter u - turnError u, cosTurnCenter u + turnError u)

def checkSinTurn (u lo hi : ℚ) : Bool :=
  decide (0 ≤ u ∧ u ≤ 1 ∧ lo ≤ (sinTurnBounds u).1 ∧ (sinTurnBounds u).2 ≤ hi)

def checkCosTurn (u lo hi : ℚ) : Bool :=
  decide (0 ≤ u ∧ u ≤ 1 ∧ lo ≤ (cosTurnBounds u).1 ∧ (cosTurnBounds u).2 ≤ hi)

noncomputable section

private def sinTaylorReal (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 25,
    (-1 : ℝ)^k * x^(2*k+1) / (Nat.factorial (2*k+1) : ℝ)

private def cosTaylorReal (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 25,
    (-1 : ℝ)^k * x^(2*k) / (Nat.factorial (2*k) : ℝ)

private def sinTaylorN (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n,
    (-1 : ℝ)^k * x^(2*k+1) / (Nat.factorial (2*k+1) : ℝ)

private def cosTaylorN (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n,
    (-1 : ℝ)^k * x^(2*k) / (Nat.factorial (2*k) : ℝ)

private def expTaylor50 (x : ℝ) : ℂ :=
  (cosTaylorReal x : ℂ) + (sinTaylorReal x : ℂ) * Complex.I

private theorem expTaylor_pair_sum (n : ℕ) (x : ℝ) :
    (∑ m ∈ Finset.range (2*n),
      ((x : ℂ) * Complex.I)^m / (Nat.factorial m : ℂ)) =
      (cosTaylorN n x : ℂ) + (sinTaylorN n x : ℂ) * Complex.I := by
  induction n with
  | zero => simp [sinTaylorN, cosTaylorN]
  | succ n ih =>
      have hIeven : Complex.I^(2*n) = (-1 : ℂ)^n := by
        rw [pow_mul, Complex.I_sq]
      have heven : ((x : ℂ) * Complex.I)^(2*n) / (Nat.factorial (2*n) : ℂ) =
          (((-1 : ℝ)^n * x^(2*n) / (Nat.factorial (2*n) : ℝ) : ℝ) : ℂ) := by
        rw [mul_pow, hIeven]
        push_cast
        ring
      have hodd : ((x : ℂ) * Complex.I)^(2*n+1) /
            (Nat.factorial (2*n+1) : ℂ) =
          (((-1 : ℝ)^n * x^(2*n+1) / (Nat.factorial (2*n+1) : ℝ) : ℝ) : ℂ) * Complex.I := by
        rw [show 2*n+1 = (2*n)+1 by omega, pow_succ, mul_pow, hIeven]
        push_cast
        ring
      rw [show 2*(n+1)=2*n+1+1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, heven, hodd]
      simp only [sinTaylorN, cosTaylorN, Finset.sum_range_succ]
      push_cast
      ring

private theorem expTaylor50_eq_sum (x : ℝ) : expTaylor50 x =
    ∑ m ∈ Finset.range 50,
      ((x : ℂ) * Complex.I)^m / (Nat.factorial m : ℂ) := by
  simpa [expTaylor50, sinTaylorReal, cosTaylorReal,
    sinTaylorN, cosTaylorN] using (expTaylor_pair_sum 25 x).symm

private theorem expTaylor50_im (x : ℝ) : (expTaylor50 x).im = sinTaylorReal x := by
  simp [expTaylor50, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]

private theorem expTaylor50_re (x : ℝ) : (expTaylor50 x).re = cosTaylorReal x := by
  simp [expTaylor50, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]

private theorem expTaylor50_error (x : ℝ) (hx : |x| ≤ 7) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - expTaylor50 x‖ ≤
      (1 : ℝ) / 1000000000000000000000 := by
  have hnorm : ‖(x : ℂ) * Complex.I‖ = |x| := by
    simp
  have hstep : ‖(x : ℂ) * Complex.I‖ / (Nat.succ 50 : ℝ) ≤ (1 : ℝ) / 2 := by
    rw [hnorm]
    nlinarith
  have h := Complex.exp_bound' (x := (x : ℂ) * Complex.I) (n := 50) hstep
  have hp : ‖(x : ℂ) * Complex.I‖ ^ 50 / (Nat.factorial 50 : ℝ) * 2 ≤
      (1 : ℝ) / 1000000000000000000000 := by
    rw [hnorm]
    calc
      |x|^50 / (Nat.factorial 50 : ℝ) * 2 ≤
          (7 : ℝ)^50 / (Nat.factorial 50 : ℝ) * 2 := by
            gcongr
      _ ≤ 1 / 1000000000000000000000 := by norm_num [Nat.factorial]
  calc
    ‖Complex.exp ((x : ℂ) * Complex.I) - expTaylor50 x‖ ≤
        ‖(x : ℂ) * Complex.I‖^50 / (Nat.factorial 50 : ℝ) * 2 := by
          rw [expTaylor50_eq_sum]
          exact h
    _ ≤ (1 : ℝ) / 1000000000000000000000 := hp

private theorem sinTaylor50_error (x : ℝ) (hx : |x| ≤ 7) :
    |Real.sin x - sinTaylorReal x| ≤
      (1 : ℝ) / 1000000000000000000000 := by
  have h := expTaylor50_error x hx
  have hi := Complex.abs_im_le_norm
    (Complex.exp ((x : ℂ) * Complex.I) - expTaylor50 x)
  rw [Complex.sub_im, expTaylor50_im, Complex.exp_ofReal_mul_I_im] at hi
  simpa [sub_eq_add_neg] using hi.trans h

private theorem cosTaylor50_error (x : ℝ) (hx : |x| ≤ 7) :
    |Real.cos x - cosTaylorReal x| ≤
      (1 : ℝ) / 1000000000000000000000 := by
  have h := expTaylor50_error x hx
  have hr := Complex.abs_re_le_norm
    (Complex.exp ((x : ℂ) * Complex.I) - expTaylor50 x)
  rw [Complex.sub_re, expTaylor50_re, Complex.exp_ofReal_mul_I_re] at hr
  simpa [sub_eq_add_neg] using hr.trans h

private theorem piApprox_error :
    |Real.pi - (piApprox : ℝ)| ≤ (1 : ℝ) / 200000000000000000000 := by
  rw [abs_le]
  constructor <;> norm_num [piApprox] <;>
    linarith [Real.pi_gt_d20, Real.pi_lt_d20]

private theorem trigArgumentErrorScale :
    2 * (1 / (200000000000000000000 : ℝ)) =
      (1 : ℝ) / 100000000000000000000 := by
  norm_num

private theorem taylorCastSin (x : ℚ) :
    (sinTaylor x : ℝ) = sinTaylorReal x := by
  rw [sinTaylor_eq_sum]
  simp [sinTaylorReal, sinTaylorTerm, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_div]

private theorem taylorCastCos (x : ℚ) :
    (cosTaylor x : ℝ) = cosTaylorReal x := by
  rw [cosTaylor_eq_sum]
  simp [cosTaylorReal, cosTaylorTerm, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_div]

/-- Retain the argument-dependent exponential remainder instead of paying
the fixed seven-radian envelope. This supports sharper rational pi bounds
with the same Taylor polynomial and the same continuous semantics. -/
private theorem expTaylor50_error_bound (x B : ℝ) (hB : B ≤ 7) (hx : |x| ≤ B) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - expTaylor50 x‖ ≤
      2 * B^50 / (Nat.factorial 50 : ℝ) := by
  have hnorm : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  have hstep : ‖(x : ℂ) * Complex.I‖ / (Nat.succ 50 : ℝ) ≤ (1 : ℝ) / 2 := by
    rw [hnorm]
    nlinarith
  calc
    _ ≤ |x|^50 / (Nat.factorial 50 : ℝ) * 2 := by
      rw [expTaylor50_eq_sum]
      simpa only [hnorm] using
        Complex.exp_bound' (x := (x : ℂ) * Complex.I) (n := 50) hstep
    _ ≤ B^50 / (Nat.factorial 50 : ℝ) * 2 := by gcongr
    _ = _ := by ring

/-- A variable-radius enclosure for the existing rational sine polynomial. -/
theorem sinTaylor_error_bound (x B : ℚ) (_hB0 : 0 ≤ B) (hB : B ≤ 7) (hx : |x| ≤ B) :
    |Real.sin (x : ℝ) - (sinTaylor x : ℝ)| ≤
      ((2 * B^50 / (Nat.factorial 50 : ℚ) : ℚ) : ℝ) := by
  have he := expTaylor50_error_bound (x : ℝ) (B : ℝ)
    (by exact_mod_cast hB) (by exact_mod_cast hx)
  have hi := Complex.abs_im_le_norm
    (Complex.exp (((x : ℝ) : ℂ) * Complex.I) - expTaylor50 (x : ℝ))
  rw [Complex.sub_im, expTaylor50_im, Complex.exp_ofReal_mul_I_im] at hi
  rw [taylorCastSin]
  simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat]
    using hi.trans he

/-- A variable-radius enclosure for the existing rational cosine polynomial. -/
theorem cosTaylor_error_bound (x B : ℚ) (_hB0 : 0 ≤ B) (hB : B ≤ 7) (hx : |x| ≤ B) :
    |Real.cos (x : ℝ) - (cosTaylor x : ℝ)| ≤
      ((2 * B^50 / (Nat.factorial 50 : ℚ) : ℚ) : ℝ) := by
  have he := expTaylor50_error_bound (x : ℝ) (B : ℝ)
    (by exact_mod_cast hB) (by exact_mod_cast hx)
  have hr := Complex.abs_re_le_norm
    (Complex.exp (((x : ℝ) : ℂ) * Complex.I) - expTaylor50 (x : ℝ))
  rw [Complex.sub_re, expTaylor50_re, Complex.exp_ofReal_mul_I_re] at hr
  rw [taylorCastCos]
  simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat]
    using hr.trans he

/-- Uniform Taylor enclosure for an exact rational radian argument. The
argument is rational; no interval containing zero is used to establish an
equality or trigonometric identity. -/
def radianError : ℚ := 1 / 1000000000000000000000

def sinRadianBounds (x : ℚ) : ℚ × ℚ :=
  (sinTaylor x - radianError, sinTaylor x + radianError)

def cosRadianBounds (x : ℚ) : ℚ × ℚ :=
  (cosTaylor x - radianError, cosTaylor x + radianError)

def checkSinRadian (x lo hi : ℚ) : Bool :=
  decide (|x| ≤ 7 ∧ lo ≤ (sinRadianBounds x).1 ∧ (sinRadianBounds x).2 ≤ hi)

def checkCosRadian (x lo hi : ℚ) : Bool :=
  decide (|x| ≤ 7 ∧ lo ≤ (cosRadianBounds x).1 ∧ (cosRadianBounds x).2 ≤ hi)

theorem sinRadian_enclosed (x : ℚ) (hx : |x| ≤ 7) :
    (sinRadianBounds x).1 ≤ Real.sin x ∧
      Real.sin x ≤ (sinRadianBounds x).2 := by
  have hxR : |(x : ℝ)| ≤ 7 := by exact_mod_cast hx
  have he := sinTaylor50_error (x : ℝ) hxR
  rw [← taylorCastSin x] at he
  have hlo : -((radianError : ℚ) : ℝ) ≤ Real.sin x - (sinTaylor x : ℝ) := by
    have h := (abs_le.mp he).1
    norm_num [radianError] at h ⊢
    exact h
  have hhi : Real.sin x - (sinTaylor x : ℝ) ≤ (radianError : ℝ) := by
    have h := (abs_le.mp he).2
    norm_num [radianError] at h ⊢
    exact h
  constructor <;> simp [sinRadianBounds] <;> linarith

theorem cosRadian_enclosed (x : ℚ) (hx : |x| ≤ 7) :
    (cosRadianBounds x).1 ≤ Real.cos x ∧
      Real.cos x ≤ (cosRadianBounds x).2 := by
  have hxR : |(x : ℝ)| ≤ 7 := by exact_mod_cast hx
  have he := cosTaylor50_error (x : ℝ) hxR
  rw [← taylorCastCos x] at he
  have hlo : -((radianError : ℚ) : ℝ) ≤ Real.cos x - (cosTaylor x : ℝ) := by
    have h := (abs_le.mp he).1
    norm_num [radianError] at h ⊢
    exact h
  have hhi : Real.cos x - (cosTaylor x : ℝ) ≤ (radianError : ℝ) := by
    have h := (abs_le.mp he).2
    norm_num [radianError] at h ⊢
    exact h
  constructor <;> simp [cosRadianBounds] <;> linarith

theorem sinRadianBounds_sound (x lo hi : ℚ)
    (h : checkSinRadian x lo hi = true) :
    (lo : ℝ) ≤ Real.sin x ∧ Real.sin x ≤ (hi : ℝ) := by
  have h' := of_decide_eq_true h
  rcases h' with ⟨hx, hlo, hhi⟩
  obtain ⟨hslo, hshi⟩ := sinRadian_enclosed x hx
  have hloR : (lo : ℝ) ≤ ((sinRadianBounds x).1 : ℝ) := by exact_mod_cast hlo
  have hhiR : ((sinRadianBounds x).2 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi
  exact ⟨hloR.trans hslo, hshi.trans hhiR⟩

theorem cosRadianBounds_sound (x lo hi : ℚ)
    (h : checkCosRadian x lo hi = true) :
    (lo : ℝ) ≤ Real.cos x ∧ Real.cos x ≤ (hi : ℝ) := by
  have h' := of_decide_eq_true h
  rcases h' with ⟨hx, hlo, hhi⟩
  obtain ⟨hslo, hshi⟩ := cosRadian_enclosed x hx
  have hloR : (lo : ℝ) ≤ ((cosRadianBounds x).1 : ℝ) := by exact_mod_cast hlo
  have hhiR : ((cosRadianBounds x).2 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi
  exact ⟨hloR.trans hslo, hshi.trans hhiR⟩

theorem sinTurn_enclosed (u : ℚ) (hu : 0 ≤ u ∧ u ≤ 1) :
    (sinTurnBounds u).1 ≤ Real.sin (2 * Real.pi * u) ∧
      Real.sin (2 * Real.pi * u) ≤ (sinTurnBounds u).2 := by
  let x₀ : ℝ := 2 * (piApprox : ℝ) * u
  let x : ℝ := 2 * Real.pi * u
  have huR : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu.1
  have hx : |x₀| ≤ 7 := by
    dsimp [x₀]
    have hpi : |(piApprox : ℝ)| ≤ 13/4 := by
      rw [abs_le]
      constructor <;> norm_num [piApprox]
    have hu' : |(u : ℝ)| ≤ 1 := by
      rw [abs_le]
      constructor
      · have hnonneg : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu.1
        linarith
      · exact_mod_cast hu.2
    rw [abs_mul, abs_mul]
    norm_num
    have hprod : |(piApprox : ℝ)| * |(u : ℝ)| ≤ (13/4 : ℝ) * 1 :=
      mul_le_mul hpi hu' (abs_nonneg _) (by norm_num)
    calc
      2 * |(piApprox : ℝ)| * |(u : ℝ)| ≤
          2 * ((13/4 : ℝ) * 1) := by nlinarith
      _ ≤ 7 := by norm_num
  have hpiArg : 2 * |Real.pi - (piApprox : ℝ)| ≤
      (1 : ℝ) / 100000000000000000000 := by
    calc
      2 * |Real.pi - (piApprox : ℝ)| ≤
          2 * (1 / (200000000000000000000 : ℝ)) :=
            mul_le_mul_of_nonneg_left piApprox_error (by norm_num)
      _ = 1 / 100000000000000000000 := trigArgumentErrorScale
  have harg : |x - x₀| ≤ (u : ℝ) / 100000000000000000000 := by
    dsimp [x, x₀]
    rw [show 2 * Real.pi * (u : ℝ) -
        2 * (piApprox : ℝ) * (u : ℝ) =
          2 * (Real.pi - (piApprox : ℝ)) * (u : ℝ) by ring]
    rw [abs_mul, abs_mul]
    norm_num
    calc
      2 * |Real.pi - (piApprox : ℝ)| * |(u : ℝ)| =
          2 * |Real.pi - (piApprox : ℝ)| * (u : ℝ) := by rw [abs_of_nonneg huR]
      _ ≤ ((u : ℝ) / 100000000000000000000) := by
        calc
          2 * |Real.pi - (piApprox : ℝ)| * (u : ℝ) ≤
              (1 / 100000000000000000000 : ℝ) * (u : ℝ) :=
                mul_le_mul_of_nonneg_right hpiArg huR
          _ = (u : ℝ) / 100000000000000000000 := by ring
  have htrig : |Real.sin x - (sinTaylor (2 * piApprox * u) : ℝ)| ≤
      (u : ℝ) / 100000000000000000000 +
        1 / 1000000000000000000000 := by
    have hpoly := sinTaylor50_error x₀ hx
    have hcast := taylorCastSin (2 * piApprox * u)
    have hlip := Real.abs_sin_sub_sin_le x x₀
    have hpoly' : |Real.sin x₀ - (sinTaylor (2 * piApprox * u) : ℝ)| ≤
        (1 : ℝ) / 1000000000000000000000 := by
      rw [hcast]
      simpa [x₀] using hpoly
    calc
      _ ≤ |Real.sin x - Real.sin x₀| +
          |Real.sin x₀ - (sinTaylor (2 * piApprox * u) : ℝ)| := abs_sub_le _ _ _
      _ ≤ |x - x₀| +
          (1 : ℝ) / 1000000000000000000000 := add_le_add hlip hpoly'
      _ ≤ (u : ℝ) / 100000000000000000000 +
          1 / 1000000000000000000000 := add_le_add harg (le_refl _)
  have htrig' : |Real.sin x - (sinTurnCenter u : ℝ)| ≤ (turnError u : ℝ) := by
    simpa [turnError, sinTurnCenter] using htrig
  have hcentre : (sinTurnCenter u : ℝ) = sinTaylorReal x₀ := by
    simpa [sinTurnCenter, x₀] using taylorCastSin (2 * piApprox * u)
  have hlo : ((sinTurnBounds u).1 : ℝ) =
      (sinTurnCenter u : ℝ) - (turnError u : ℝ) := by simp [sinTurnBounds]
  have hhi : ((sinTurnBounds u).2 : ℝ) =
      (sinTurnCenter u : ℝ) + (turnError u : ℝ) := by simp [sinTurnBounds]
  have htriglo := (abs_le.mp htrig').1
  have htrighi := (abs_le.mp htrig').2
  constructor <;> rw [hlo, hhi, hcentre] at * <;> dsimp [x] at * <;> linarith

theorem cosTurn_enclosed (u : ℚ) (hu : 0 ≤ u ∧ u ≤ 1) :
    (cosTurnBounds u).1 ≤ Real.cos (2 * Real.pi * u) ∧
      Real.cos (2 * Real.pi * u) ≤ (cosTurnBounds u).2 := by
  let x₀ : ℝ := 2 * (piApprox : ℝ) * u
  let x : ℝ := 2 * Real.pi * u
  have huR : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu.1
  have hx : |x₀| ≤ 7 := by
    dsimp [x₀]
    have hpi : |(piApprox : ℝ)| ≤ 13/4 := by
      rw [abs_le]
      constructor <;> norm_num [piApprox]
    have hu' : |(u : ℝ)| ≤ 1 := by
      rw [abs_le]
      constructor
      · have hnonneg : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu.1
        linarith
      · exact_mod_cast hu.2
    rw [abs_mul, abs_mul]
    norm_num
    calc
      2 * |(piApprox : ℝ)| * |(u : ℝ)| ≤
          2 * (13/4 : ℝ) * 1 := by
        have hprod : |(piApprox : ℝ)| * |(u : ℝ)| ≤ (13/4 : ℝ) * 1 :=
          mul_le_mul hpi hu' (abs_nonneg _) (by norm_num)
        nlinarith
      _ ≤ 7 := by norm_num
  have hpiArg : 2 * |Real.pi - (piApprox : ℝ)| ≤
      (1 : ℝ) / 100000000000000000000 := by
    calc
      2 * |Real.pi - (piApprox : ℝ)| ≤
          2 * (1 / (200000000000000000000 : ℝ)) :=
            mul_le_mul_of_nonneg_left piApprox_error (by norm_num)
      _ = 1 / 100000000000000000000 := trigArgumentErrorScale
  have harg : |x - x₀| ≤ (u : ℝ) / 100000000000000000000 := by
    dsimp [x, x₀]
    rw [show 2 * Real.pi * (u : ℝ) -
        2 * (piApprox : ℝ) * (u : ℝ) =
          2 * (Real.pi - (piApprox : ℝ)) * (u : ℝ) by ring]
    rw [abs_mul, abs_mul]
    norm_num
    calc
      2 * |Real.pi - (piApprox : ℝ)| * |(u : ℝ)| =
          2 * |Real.pi - (piApprox : ℝ)| * (u : ℝ) := by rw [abs_of_nonneg huR]
      _ ≤ ((u : ℝ) / 100000000000000000000) := by
        calc
          2 * |Real.pi - (piApprox : ℝ)| * (u : ℝ) ≤
              (1 / 100000000000000000000 : ℝ) * (u : ℝ) :=
                mul_le_mul_of_nonneg_right hpiArg huR
          _ = (u : ℝ) / 100000000000000000000 := by ring
  have htrig : |Real.cos x - (cosTaylor (2 * piApprox * u) : ℝ)| ≤
      (u : ℝ) / 100000000000000000000 +
        1 / 1000000000000000000000 := by
    have hpoly := cosTaylor50_error x₀ hx
    have hcast := taylorCastCos (2 * piApprox * u)
    have hlip := Real.abs_cos_sub_cos_le x x₀
    have hpoly' : |Real.cos x₀ - (cosTaylor (2 * piApprox * u) : ℝ)| ≤
        (1 : ℝ) / 1000000000000000000000 := by
      rw [hcast]
      simpa [x₀] using hpoly
    calc
      _ ≤ |Real.cos x - Real.cos x₀| +
          |Real.cos x₀ - (cosTaylor (2 * piApprox * u) : ℝ)| := abs_sub_le _ _ _
      _ ≤ |x - x₀| +
          (1 : ℝ) / 1000000000000000000000 := add_le_add hlip hpoly'
      _ ≤ (u : ℝ) / 100000000000000000000 +
          1 / 1000000000000000000000 := add_le_add harg (le_refl _)
  have htrig' : |Real.cos x - (cosTurnCenter u : ℝ)| ≤ (turnError u : ℝ) := by
    simpa [turnError, cosTurnCenter] using htrig
  have hcentre : (cosTurnCenter u : ℝ) = cosTaylorReal x₀ := by
    simpa [cosTurnCenter, x₀] using taylorCastCos (2 * piApprox * u)
  have hlo : ((cosTurnBounds u).1 : ℝ) =
      (cosTurnCenter u : ℝ) - (turnError u : ℝ) := by simp [cosTurnBounds]
  have hhi : ((cosTurnBounds u).2 : ℝ) =
      (cosTurnCenter u : ℝ) + (turnError u : ℝ) := by simp [cosTurnBounds]
  have htriglo := (abs_le.mp htrig').1
  have htrighi := (abs_le.mp htrig').2
  constructor <;> rw [hlo, hhi, hcentre] at * <;> dsimp [x] at * <;> linarith

theorem sinTurnBounds_sound (u lo hi : ℚ) (h : checkSinTurn u lo hi = true) :
    (lo : ℝ) ≤ Real.sin (2 * Real.pi * u) ∧
      Real.sin (2 * Real.pi * u) ≤ (hi : ℝ) := by
  have h' := of_decide_eq_true h
  rcases h' with ⟨hu0, hu1, hlo, hhi⟩
  obtain ⟨hslo, hshi⟩ := sinTurn_enclosed u ⟨hu0, hu1⟩
  have hloR : (lo : ℝ) ≤ ((sinTurnBounds u).1 : ℝ) := by exact_mod_cast hlo
  have hhiR : ((sinTurnBounds u).2 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi
  exact ⟨hloR.trans hslo, hshi.trans hhiR⟩

theorem cosTurnBounds_sound (u lo hi : ℚ) (h : checkCosTurn u lo hi = true) :
    (lo : ℝ) ≤ Real.cos (2 * Real.pi * u) ∧
      Real.cos (2 * Real.pi * u) ≤ (hi : ℝ) := by
  have h' := of_decide_eq_true h
  rcases h' with ⟨hu0, hu1, hlo, hhi⟩
  obtain ⟨hslo, hshi⟩ := cosTurn_enclosed u ⟨hu0, hu1⟩
  have hloR : (lo : ℝ) ≤ ((cosTurnBounds u).1 : ℝ) := by exact_mod_cast hlo
  have hhiR : ((cosTurnBounds u).2 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi
  exact ⟨hloR.trans hslo, hshi.trans hhiR⟩

end
end DiskCovering.Exact.Interval.RationalTrig
